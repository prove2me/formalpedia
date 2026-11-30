-- Prove2me | solution 1 for Hlawka320.advB0Span5p39
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:28:06.777278+00:00
-- url     : https://prove2.me/submissions/64bf9e95-d9cb-4e57-a8ea-d98d0ea04fb8

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span5p39_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_0_valid : cap_adv320B0Span5p39_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p39_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_1_valid : cap_adv320B0Span5p39_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p39_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_2_valid : cap_adv320B0Span5p39_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p39_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_3_valid : cap_adv320B0Span5p39_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p39_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_4_valid : cap_adv320B0Span5p39_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p39_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_0_5_valid : cap_adv320B0Span5p39_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p39_0 : ChartReplay 64 58 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 10171628153145808106082772304850404439551405990391099749504661661924832511010176711606508221109078367467056708819016543380656980438406920386668014956144529233677775245418957624408190845966815343120508541972708758972796661329381652322548004967196137178324612711798093696728732013020271064045992035225290425820601966968001939712410214078095156302461924593061706364008739112840887802008022816570818524461526811200413669606640804228982383599178113150907394475081312442633774590070089785233337511054113908811893364332815517861773520419752176024484598512624287769154250293163858539818870085859595761765311856874862020924809553170829624191268914548200031321068268873781933385418223049841525614430761804469748299188321150762725166613821755055156173030445580919600629334248713452989384508069989545991288597423130974565577576910533603559570679736582330331498741868571975284191861006968817979238655461869571280916670148490279623878727262532565720691639278234499647392127832039385927230262216383164888175830940221973631157641988452316462497391198663510960655958508436351903282322258793410655755183092436829038703499080445048151365906723223293495436896934386670632501609218516742700757545763721638695907977736430771665091880277772479715491062977332386325951611045990279123138554574009107182033113135391828442897387773284968484100247473552769752127412568724177155207906020977701303881803963911310056278604559161889482647350891694506893602376223737785936653144672920125667926802899202349926610254135941490675441108163 j.val
  caps := ![cap_adv320B0Span5p39_0_0,cap_adv320B0Span5p39_0_1,cap_adv320B0Span5p39_0_2,cap_adv320B0Span5p39_0_3,cap_adv320B0Span5p39_0_4,cap_adv320B0Span5p39_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p39_0_0 : ReplayLeaf 58 6 := (decodeReplayLeaf 11 2590179212725569667734912747750178658866630719184353491494136545380272428303407806953083566859299840020741662032030949896563186177992423128579449581621529980966305202432 (-79380194682333407733/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_1 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 3050178963220093342244387084532985935195859320704274613772785425218208055668616372079867610740101619782323322676017762984963141015285338293269577644535051509851213952728668759911992446136008128077718857553443710674313072185812219593576479288131840 (-487796565997859679/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_2 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2817505866678605002998368472459331655698060117660178640738131418040207716642966335302952899694619083666609073228848955127613480215063032805217059099019110479706584131028657528589461354426160003820362891848075078342930764213815224521810329841631362 (-958864616167866960819/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_3 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2842157307661511946017764671693774851216701540059499084978634511955266988156268226886704402580141180189193933658475480612356158037556284990072028490010361353921014597639246360832200527572878741041675657634555401850972630075411015942689559276019841 (-7676406283416477903/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_4 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2598812340536443920228801416881657730148419483820468746805370992132941061982835944035231672133283147626481949374726135455221005423733767068294177510077029673406114198703495816185552963994290381162462419489300629576874020131201862780196033543540993 (-15352347386038389/3906250000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_5 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2830650711068047088569329977385949665674614046221253130286505528486537746208201994053912575909940933439349002904978072744132993933932893591748177117780243905680536758588343056758074744499400941687595219420585025431788885397101442348503590811402499 (-96187823335242501/25000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_6 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2844438758380948142776721759594217880423795639102800971988427476399604562075391531947174383145733030285703221913167068265709621865799481899145798407993651468498078411095739234796546811290905135362314709983006669653055661300591194012796859060461696 (-960520928196922221/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_7 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2305795692944177989503566169490230422457535825283528654908128314007357412747746663402753124208650389005522433037312503648742764039345444878859911366226026801839278661422034859686466384078812414571553237358816434869310599499404899893170422947188995 (-245769191627602020717/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_8 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2589071178904879198950174673051663527251484888431660021099660916426028458048094360505107573397903308722110189568113375037903586200406138777615124086969390486306961642136027800837423050152359064873750365214364689227095314277127283493415720988639488 (-118546487973348306681/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_9 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2625816626877695131747007475197310143039503367225698404410180312349366042196633689006403904316703673186025057121052259010769564354559744530939316143859494820469742714705028309912602950918039614101812764537662372524092263119366991813988414443421952 (-238911038658854073/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_10 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 1932307337374476225461076215932087398038868049776575593316452587599302731598170210780508622624804924099871198593532502618918361384176301328417047637351814663745939545270556276432669085086026852236130722267828892296277994627994741533071204235071618 (-1952357822923612155549/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_11 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 1817109209310024906428423051686263302650523731789807079750356194135015057842566735037891064342020833598093949662908557041904113927116721421456558942905172042609556097417506674333389309725090910029931540118068136616930226054139530877505500210618629 (-1954164453143124865419/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_12 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2083731277130745019380217328057908697493832860820331590176626967306063748475381191236327335053930785676986830955113806896016650911902295254724656751188531419414015491210239671438469996950753656147152168310824529650182749025626551376930737566187777 (-59262943365694588587/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_0_13 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 1134175364650421162760574596934456387277067933709134244983290629267787841491407104175601175861338460814156664145970011230113041009813381995030374991110770043723790545766135960542910331103326429196588547992270602411566168822978354512143092859150595 (-972327625402640919447/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p39_0 : ChartTree 58 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_0_0)
          (.leaf leaf_adv320B0Span5p39_0_1))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_0_2)
          (.leaf leaf_adv320B0Span5p39_0_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B0Span5p39_0_4)
          (.leaf leaf_adv320B0Span5p39_0_5))
        (.split 0 true
          (.leaf leaf_adv320B0Span5p39_0_6)
          (.leaf leaf_adv320B0Span5p39_0_7))))
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_0_8)
          (.leaf leaf_adv320B0Span5p39_0_9))
        (.leaf leaf_adv320B0Span5p39_0_10))
      (.split 1 false
        (.leaf leaf_adv320B0Span5p39_0_11)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p39_0_12)
          (.leaf leaf_adv320B0Span5p39_0_13))))

private theorem support_adv320B0Span5p39_0 : ∀ j, ((model_adv320B0Span5p39_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p39_0_0_valid : leaf_adv320B0Span5p39_0_0.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p39_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_1_valid : leaf_adv320B0Span5p39_0_1.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p39_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_2_valid : leaf_adv320B0Span5p39_0_2.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p39_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_3_valid : leaf_adv320B0Span5p39_0_3.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p39_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_4_valid : leaf_adv320B0Span5p39_0_4.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p39_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_5_valid : leaf_adv320B0Span5p39_0_5.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p39_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_6_valid : leaf_adv320B0Span5p39_0_6.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p39_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_7_valid : leaf_adv320B0Span5p39_0_7.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p39_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_8_valid : leaf_adv320B0Span5p39_0_8.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p39_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_9_valid : leaf_adv320B0Span5p39_0_9.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p39_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_10_valid : leaf_adv320B0Span5p39_0_10.Valid model_adv320B0Span5p39_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p39_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_11_valid : leaf_adv320B0Span5p39_0_11.Valid model_adv320B0Span5p39_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p39_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_12_valid : leaf_adv320B0Span5p39_0_12.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p39_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_0_13_valid : leaf_adv320B0Span5p39_0_13.Valid model_adv320B0Span5p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p39_0_13 (by decide +kernel)

private theorem valid_adv320B0Span5p39_0 : tree_adv320B0Span5p39_0.Valid model_adv320B0Span5p39_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p39_0_0_valid,leaf_adv320B0Span5p39_0_1_valid⟩,⟨leaf_adv320B0Span5p39_0_2_valid,leaf_adv320B0Span5p39_0_3_valid⟩⟩,⟨⟨leaf_adv320B0Span5p39_0_4_valid,leaf_adv320B0Span5p39_0_5_valid⟩,⟨leaf_adv320B0Span5p39_0_6_valid,leaf_adv320B0Span5p39_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p39_0_8_valid,leaf_adv320B0Span5p39_0_9_valid⟩,leaf_adv320B0Span5p39_0_10_valid⟩,⟨leaf_adv320B0Span5p39_0_11_valid,⟨leaf_adv320B0Span5p39_0_12_valid,leaf_adv320B0Span5p39_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p39_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p39_0.orders model_adv320B0Span5p39_0.signs := by
    simpa only [model_adv320B0Span5p39_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p39_0.orders model_adv320B0Span5p39_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p39_0.orders model_adv320B0Span5p39_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p39_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p39_0_0_valid
    · exact cap_adv320B0Span5p39_0_1_valid
    · exact cap_adv320B0Span5p39_0_2_valid
    · exact cap_adv320B0Span5p39_0_3_valid
    · exact cap_adv320B0Span5p39_0_4_valid
    · exact cap_adv320B0Span5p39_0_5_valid
  have hExtra : model_adv320B0Span5p39_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p39_0.extra.bound := by
    simp only [model_adv320B0Span5p39_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p39_0.signs i (model_adv320B0Span5p39_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p39_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p39_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p39_0 valid_adv320B0Span5p39_0
private def cap_adv320B0Span5p39_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p39_1_1_valid : cap_adv320B0Span5p39_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p39_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p39_1 : ChartReplay 64 58 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 16096613221701910723889320750357950247394798335372356268432966529947874560498906800946951900967839219531606667283375746342354255301444418191504949082965860197800602698888762007799286953062522221547540675567051258565451790612287131454105544551922750812453349187368473028361684887729577312046996699306997546482305610725814277289447494209298420038184354858293550101276811078128416326492755399200177258127562810551207108027284182271518994237373085537977747432006536425394105861449829028070583698973224405462786149078686076109498850321827790660159436166793419428617572272358791991820168509477023148068447225802592483087103619277297820511885420508203423261457705327486844006117524582752777144804312057483132687024586388479565708981200976012107728844644893461640999876857867446942304286205325336649818664661712518566966801756701877519502029436237641333074574779842977048647137934248012436984473288848290601852913642995191013164401090234050228731109458064280051110707968614798913717538838251466397318105453226996578918705614122934536661574672465458290064908971443212516987145047146652154287937917638146196277086321695720839335931592651017840938784444476285681068238726393639409154347240250299696154105171098259462692742749314129092074276501739002577711190842366098178417938043732616214549868674445832839655792791420841024780818328161430071463693780775956595380141991040837926976391711583364662795847412202745321266585972238290465173951347452148907203248417225608187933881071807029191704215342344870325682564565 j.val
  caps := ![cap_adv320B0Span5p39_0_0,cap_adv320B0Span5p39_1_1,cap_adv320B0Span5p39_0_1,cap_adv320B0Span5p39_0_2,cap_adv320B0Span5p39_0_3,cap_adv320B0Span5p39_0_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p39_1_0 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2776917037699312783758761161734104430016837064664541034599872155289608665115410461824319127903909859151068936119834860875904345025383820786096345395824468356064222120986211749000882178680539200910788551203576813572022602635868313926260399611859200 (-991578263346492024663/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_1 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 3045314698785170901030273833848433725562224415262636053673774743683150609635460673048726658565612482669703310463904063465134261897728147456604309193862186403328815005813514281312185741317142507532250557615342762013410299596559973502638305865040128 (-60930834729068685669/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_2 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2815877829279727125677668102772071123150296955486408050077240066981006347770177321901739340035143948699716311340844674149660072422080488712988773408931223716118964179279227588802667711933150022481246555430159641709718982883251532122703502264721538 (-958853194622362671351/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_3 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2845597872874219894105874739368865571441173117743932182859169938329717178956229099064081944463706454028481012747182371833666616651721289948344946435586909329069538383885515423601185245299303364437342763978172506767863226011661103040130659623739521 (-38376612542410017/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_4 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2571827120548961425709042805403828402213905827493854340630836767464599153534502825948376254473029032469384628330833442082256823697114285136295855367473730506094045556953210136384410420640422288216679914182187490074527132419380890747113193839898882 (-7848408805340164857/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_5 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2830617631465196436416080589637294814486928413718886823291073571488264110822645141763855826852874958075046269817423945448279346183151624537671412602243627783873306032972890080438575285648247181474365859932517498524825127819715926134952413201367300 (-60130401066689927433/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_6 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2843739137804123843819722425003855820964184190947171138888036109101148944882803550261155283266356272187647830125911770652177175836111936563897658577515014591296081265068124308132022773879760196824247462780471140003043757134296146752328301946925187 (-1922006453160337102773/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_7 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2299065400298372086026773604916434588799625722499986241638436597309699562415372585354515904558308768931184664857715983467040813607283802851542537813837548153375826888114446246420599233853487818136418388269003707008690715651821317814223050082439428 (-246163202608860083919/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_8 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2589894314030301599642527940007110121495411447443080601551495136485328848051761048743799647574071382694292991031963130527362601860586430100182966316407432472497418520742977815684854834236281759374123670585726550138789252560884080518247684869128448 (-9484275026106519/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_9 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2653889566719541245469071001233965823416504868275621537585376423594822341872071186215718413209448001879545069816740040347594340447017919850019993210692369221664642035559192317051189404884147241939549409358543714986892483086646542797329728675709184 (-957826568403377139/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_10 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 1901795831723118952635132715883164250960233792190795978683082346920733438084948791771225415120662581094161283932972431530838956495059262837089601427705061260750803972947920804631589670898843812125929905095672330023264880068615875367310588321464450 (-1953216945352279402029/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_11 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 2077102619611178037188870271411482612109324478161520356703958851766908688541448235143140149988100107618909589745179830569113069366438072981421053073923351034550899772155169953317745263835190571473267135015632354800760801202273668363092561394073858 (-983529643880257017/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p39_1_12 : ReplayLeaf 58 6 := (decodeReplayLeaf 16 1787119970679735293483056193430585724019363914141720094812301096279198498697704707535634083837041076014967105591772681702462547766092911072287409913100073034383253879170729089259091605193395845321053039466839232567275271188320286255908715936547076 (-994484239443759291/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p39_1 : ChartTree 58 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_1_0)
          (.leaf leaf_adv320B0Span5p39_1_1))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_1_2)
          (.leaf leaf_adv320B0Span5p39_1_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B0Span5p39_1_4)
          (.leaf leaf_adv320B0Span5p39_1_5))
        (.split 0 true
          (.leaf leaf_adv320B0Span5p39_1_6)
          (.leaf leaf_adv320B0Span5p39_1_7))))
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p39_1_8)
          (.leaf leaf_adv320B0Span5p39_1_9))
        (.leaf leaf_adv320B0Span5p39_1_10))
      (.split 0 true
        (.leaf leaf_adv320B0Span5p39_1_11)
        (.leaf leaf_adv320B0Span5p39_1_12)))

private theorem support_adv320B0Span5p39_1 : ∀ j, ((model_adv320B0Span5p39_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p39_1_0_valid : leaf_adv320B0Span5p39_1_0.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p39_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_1_valid : leaf_adv320B0Span5p39_1_1.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p39_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_2_valid : leaf_adv320B0Span5p39_1_2.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p39_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_3_valid : leaf_adv320B0Span5p39_1_3.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p39_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_4_valid : leaf_adv320B0Span5p39_1_4.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p39_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_5_valid : leaf_adv320B0Span5p39_1_5.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p39_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_6_valid : leaf_adv320B0Span5p39_1_6.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B0Span5p39_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_7_valid : leaf_adv320B0Span5p39_1_7.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p39_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_8_valid : leaf_adv320B0Span5p39_1_8.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p39_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_9_valid : leaf_adv320B0Span5p39_1_9.Valid model_adv320B0Span5p39_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p39_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_10_valid : leaf_adv320B0Span5p39_1_10.Valid model_adv320B0Span5p39_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p39_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_11_valid : leaf_adv320B0Span5p39_1_11.Valid model_adv320B0Span5p39_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p39_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p39_1_12_valid : leaf_adv320B0Span5p39_1_12.Valid model_adv320B0Span5p39_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span5p39_1_12 (by decide +kernel)

private theorem valid_adv320B0Span5p39_1 : tree_adv320B0Span5p39_1.Valid model_adv320B0Span5p39_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p39_1_0_valid,leaf_adv320B0Span5p39_1_1_valid⟩,⟨leaf_adv320B0Span5p39_1_2_valid,leaf_adv320B0Span5p39_1_3_valid⟩⟩,⟨⟨leaf_adv320B0Span5p39_1_4_valid,leaf_adv320B0Span5p39_1_5_valid⟩,⟨leaf_adv320B0Span5p39_1_6_valid,leaf_adv320B0Span5p39_1_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p39_1_8_valid,leaf_adv320B0Span5p39_1_9_valid⟩,leaf_adv320B0Span5p39_1_10_valid⟩,⟨leaf_adv320B0Span5p39_1_11_valid,leaf_adv320B0Span5p39_1_12_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p39_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p39_1.orders model_adv320B0Span5p39_1.signs := by
    simpa only [model_adv320B0Span5p39_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p39_1.orders model_adv320B0Span5p39_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p39_1.orders model_adv320B0Span5p39_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p39_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p39_0_0_valid
    · exact cap_adv320B0Span5p39_1_1_valid
    · exact cap_adv320B0Span5p39_0_1_valid
    · exact cap_adv320B0Span5p39_0_2_valid
    · exact cap_adv320B0Span5p39_0_3_valid
    · exact cap_adv320B0Span5p39_0_4_valid
  have hExtra : model_adv320B0Span5p39_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p39_1.extra.bound := by
    simp only [model_adv320B0Span5p39_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p39_1.signs i (model_adv320B0Span5p39_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p39_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p39_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p39_1 valid_adv320B0Span5p39_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p39_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p39_1 p ha hb X h

#print axioms solution
