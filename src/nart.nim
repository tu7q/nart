import raylib, random, hashes, sequtils, algorithm, math

func average(a, b: float, w: float = 0.5): float = 
  result = w * a + (1 - w) * b

func well(x: float): float =
  result = 1.0 - 2.0 / (1 + x*x) ^ 8 

func tent(x: float): float =
  result = 1 - 2.0 * abs(x)

const
  imageWidth = 512
  imageHeight = 512

type 
  Type = array[3, float]
  Function = seq[Op]
  OpKind = enum
    okVariableX,
    okVariableY,
    okConstant,
    okSum,
    okProduct,
    okMod,
    okWell,
    okTent,
    okSin,
    okLevel,
    okMix,
    okTan,
    okRecp,
    okExp,
  Op = object
    case kind: OpKind
    of okConstant:
      value: Type
    of okLevel:
      threshold: Type
    of okVariableX, okVariableY, okSum, okProduct, okMod, okWell, okTent, okSin, okMix, okTan, okRecp, okExp: 
      nil

func `*`*(t1, t2: Type): Type = 
  result = [t1[0] * t2[0], t1[1] * t2[1], t1[2] * t2[2]]
    
func `+`*(t1, t2: Type): Type =
  # result = [average(t1[0], t2[0]), average(t1[0], t2[0]), average(t1[0], t2[0])]
  result = [0.5 * (t1[0] + t2[0]), 0.5*(t1[1] + t2[1]), 0.5*(t1[2] + t2[2])]

func `%`*(t1, t2: Type): Type =
  result = [
    t1[0] mod t2[0],
    t1[1] mod t2[1],
    t1[2] mod t2[2],
  ]

func arity(kind: OpKind): uint =
  case kind
  of okVariableX, okVariableY, okConstant:
    result = 0
  of okWell, okTent, okSin, okTan, okRecp, okExp:
    result = 1
  of okSum, okProduct, okMod:
    result = 2
  of okLevel, okMix:
    result = 3

func arity*(op: Op): uint =
  result = arity(op.kind)

func eval*(f: Function, x: float, y: float, i: uint = 0): (uint, Type) =
  let op = f[i]
  case op.kind
  of okVariableX:
    result = (i+1, [x, x, x])
  of okVariableY:
    result = (i+1, [y, y, y])
  of okConstant:
    result = (i+1, op.value)
  of okSum:
    let (j, a) = eval(f, x, y, i + 1)
    let (k, b) = eval(f, x, y, j)
    result = (k, a + b)
  of okProduct:
    let (j, a) = eval(f, x, y, i + 1)
    let (k, b) = eval(f, x, y, j)
    result = (k, a * b)
  of okMod:
    let (j, a) = eval(f, x, y, i + 1)
    let (k, b) = eval(f, x, y, j)
    result = (k, a % b)
  of okWell:
    let (j, a) = eval(f, x, y, i + 1)
    result = (j, [well(a[0]), well(a[1]), well(a[2])])
  of okTent:
    let (j, a) = eval(f, x, y, i + 1)
    result = (j, [tent(a[0]), tent(a[1]), tent(a[2])])
  of okSin:
    let (j, a) = eval(f, x, y, i + 1)
    result = (j, [sin(a[0]), sin(a[1]), sin(a[2])])
  of okLevel:
    let (j, a) = eval(f, x, y, i + 1)
    let (k, b) = eval(f, x, y, j)
    let (l, c) = eval(f, x, y, k)
    var r: Type
    if (a[0] < op.threshold[0]):
      r[0] = b[0]
    else:
      r[0] = c[0]
      
    if (a[1] < op.threshold[1]):
      r[1] = b[1]
    else:
      r[1] = c[1]

    if (a[2] < op.threshold[2]):
      r[2] = b[2]
    else:
      r[2] = c[2]
    result = (l, r)
  of okMix:
    let (j, a) = eval(f, x, y, i + 1)
    let (k, b) = eval(f, x, y, j)
    let (l, c) = eval(f, x, y, k)
    let w = a[0] + 1.0
    result = (l, [average(b[0], c[0], w),average(b[1], c[1], w), average(b[2], c[2], w)])
  of okTan:
    let (j, a) = eval(f, x, y, i + 1)
    result = (j, [
      max(-1, min(1, tan(a[0]))), 
      max(-1, min(1, tan(a[1]))), 
      max(-1, min(1, tan(a[2]))),
    ])
  of okRecp:
    let (j, a) = eval(f, x, y, i + 1)
    let (r1, g1, b1) = (a[0], a[1], a[2])

    var r2 = 0.0
    if r1 != 0:
      r2 = 1 / r1
      
    var g2 = 0.0
    if g1 != 0:
      g2 = 1 / g1

    var b2 = 0.0
    if b1 != 0:
      b2 = 1 / b1

    # Just realized that this should be going out of the bounds [-1, 1]
    # But I haven't noticed anything go wrong which is weird
    result = (j, [r2, b2, g2])
  of okExp:
    # Same with this..
    let (j, a) = eval(f, x, y, i + 1)
    result = (j, [exp(a[0]), exp(a[1]), exp(a[2])])
    
let 
  operations = [okVariableX, okVariableY, okConstant, okSum, okProduct, okMod, okWell, okTent, okSin, okLevel, okTan, okRecp, okExp].toSeq
  ops0 = filter(operations, proc (x: OpKind): bool = arity(x) == 0)
  ops1 = filter(operations, proc (x: OpKind): bool = arity(x) > 0)

proc generateFuncImpl(r: var Rand, s: int, f: var Function) =
  if (s <= 0):
    let i = r.rand(high(ops0))
    let kind = ops0[i]
    case kind:
    of okConstant:
      f.add(Op(kind: kind, value: [r.rand(1.0), r.rand(1.0), r.rand(1.0)]))
    else: 
      f.add(Op(kind: ops0[i]))
  else:
    let kind = ops1[r.rand(high ops1)]
    f.add(Op(kind: kind))

    var ss = newSeq[int]()
    for a in 0..arity(kind) - 1:
      ss.add(r.rand(s))
    ss.sort()

    var i: int = 0;
    for j in ss:
      generateFuncImpl(r, j - i, f)
      i = j
    generateFuncImpl(r, s - 1 - i, f)
    
proc generateFunction(r: var Rand): Function =
  var f: Function = newSeq[Op]()
  generateFuncImpl(r, 50, f)
  return f

proc draw(image: Image) =
  initWindow(image.width, image.height, "")
  defer: closeWindow()

  setTargetFPS(60)

  # load image into GPU memory
  let texture = loadTextureFromImage(image)

  while not windowShouldClose():
    beginDrawing()
    defer: endDrawing()

    drawTexture(texture, 0, 0, White)

proc main =
  stdout.write "thing: "
  var source = readLine(stdin)
  let seed   = hash(source)
  var rand   = initRand(seed)

  while true:
    let f = generateFunction(rand)
    var image = genImageColor(imageWidth, imageHeight, White)

    for x in 0..imageWidth:
      for y in 0..imageHeight:
        # Scaling from [0, axisSize] to [0, ]
        let sx = (2 * float(x) / imageWidth) - 1
        let sy = (2 * float(y) / imageHeight) - 1

        # f(x, y)
        let (_, r) = f.eval(sx, sy)
      
        # Scaling from [-1, 1] to [0, 255]
        let c = Color(
          r: uint8((r[0] + 1) * 0.5 * 255),
          g: uint8((r[1] + 1) * 0.5 * 255),
          b: uint8((r[2] + 1) * 0.5 * 255),
          a: uint8(255),
        )

        imageDrawPixel(image, int32(x), int32(y), c)
      
    initWindow(image.width, image.height, "")
    defer: closeWindow()

    setTargetFPS(60)

    # load image into GPU memory
    let texture = loadTextureFromImage(image)

    while not windowShouldClose():
      beginDrawing()
      defer: endDrawing()

      drawTexture(texture, 0, 0, White)


when isMainModule:
  main()
