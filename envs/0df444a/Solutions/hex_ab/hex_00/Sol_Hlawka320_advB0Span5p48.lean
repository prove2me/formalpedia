-- Prove2me | solution 1 for Hlawka320.advB0Span5p48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:51:18.297122+00:00
-- url     : https://prove2.me/submissions/1dc62049-c1e6-48b2-a4f5-20643998b8b4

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
private def cap_adv320B0Span5p48_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_0_valid : cap_adv320B0Span5p48_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_1_valid : cap_adv320B0Span5p48_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_2_valid : cap_adv320B0Span5p48_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_3_valid : cap_adv320B0Span5p48_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_4_valid : cap_adv320B0Span5p48_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_5_valid : cap_adv320B0Span5p48_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_6_valid : cap_adv320B0Span5p48_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p48_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p48_0_7_valid : cap_adv320B0Span5p48_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p48_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p48_0 : ChartReplay 64 41 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 126766818530468333129935566034484682671819275401325752185261389717103643744757346538954001543512395706759666366945174813637937156684476330649319113203269866518317593045517174581149019199767080445896505398328062217612335359471811089776175258432135473617418297946060243788310191365182116542120889724093200493020105573439013542644611584992853149922301975238328739858765976749830452130322864410637194752418871762578580555449414498004086457342989014080854266110240670696051786044887800404762542180682512335115764946650218294748953418439804947827542284361240611914007649515926316263629605108811412333940012146875381251342152341364311800650818294898814156375907587551830212492098138214699635217647674285307780900276035093611004570488757014202686974153452996594360859471558597461133273246545495818453124511033396735146556037332334698439341167694253305401676277478010542557774046670332989270407233530487117102603753181893196778939422443931172345201592046038167861521474360515501506058494554919975233004015510294929098418445402914836373998585920266498001353020056922201261 j.val
  caps := ![cap_adv320B0Span5p48_0_0,cap_adv320B0Span5p48_0_1,cap_adv320B0Span5p48_0_2,cap_adv320B0Span5p48_0_3,cap_adv320B0Span5p48_0_4,cap_adv320B0Span5p48_0_5,cap_adv320B0Span5p48_0_6,cap_adv320B0Span5p48_0_7]
  extra := asRow 0 0

private def leaf_adv320B0Span5p48_0_0 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 579258593239306144101217967336656679804114101405411716235797053292503840530405436213666966742580459925657992397919517936347243465140598693804722221776413189073148565044373583294698091848406943600170172618042512043263193914039803250561187409735936 (-496429260514898857059/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_1 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 3342478122040608707970055442213022901349114529256031625443160658076208831578728101068941102173358605994955461309280806280348539370167688138609220750860554904751661608030298131370429470658830569051177041565731529701045457259667589047007275845501058 (-962439154596586161/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_2 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 496053129579046499415735130056254785486346422766889201526171769893707593629631646994515885240420758026940408996525468059910635081233680978299204256991890554481121839123183565991498013394817655201228734806706639418299480218796185927455139445624962 (-195132632509859659023/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_3 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2666816710856521910799305626129806688154647211763086696662017488040176499494926130706555595131035825518915063687270510067504667861395193103540929819156551219820928707426770714190684586778698303874672170733540326052754042335598578268539099994718338 (-1932747263446091643681/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_4 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 523491774547964464657614055038617289874333113401738068665220469751127631147137537494410376494851140218550107131436889901897931208166361613397562279538192324415103075173661558650362162455182517022820686733111525460394757253472340679814695966089346 (-248585205521244267951/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_5 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 795477686947447179960513474716783557146106549822322853669325913882520876225213439495896105490794971205401192234436597311911385562882708400519604486002420411215665399703172391728787988638927763944512258659731267117928042534303763752428569837768834 (-496027751932844208183/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_6 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 735290026780968970329437776065087318413914351800577966682555186630077413104947970416136602101014953482837023297480645689549095013449449684952179695490875154757477820785119446611738782675751993512397948656882122966437588895522640514166321966137474 (-1987712640153648833547/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_7 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2900111912307052747069224102454047284806920044273189238810080915158024705478885354327184414693710213229482606833767596098456028726393629163376549145757006864193903230977500518913915021096766521024101386896428487616374042530042079049738041269362818 (-1982662673808649260609/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_0_8 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2210201735687844015577427123973416825526646615670878116859680126985374911081040184576373667696953581443082735482860577119477968973066022513727794579640365886704376767171912003679261984973687143016257817155732721733165345061138506396189189293875330 (-989808859818241000077/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p48_0 : ChartTree 41 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_0_0)
          (.leaf leaf_adv320B0Span5p48_0_1))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_0_2)
          (.leaf leaf_adv320B0Span5p48_0_3)))
      (.split 1 false
        (.leaf leaf_adv320B0Span5p48_0_4)
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_0_5)
          (.leaf leaf_adv320B0Span5p48_0_6))))
    (.split 1 false
      (.leaf leaf_adv320B0Span5p48_0_7)
      (.leaf leaf_adv320B0Span5p48_0_8))

private theorem support_adv320B0Span5p48_0 : ∀ j, ((model_adv320B0Span5p48_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p48_0_0_valid : leaf_adv320B0Span5p48_0_0.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p48_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_1_valid : leaf_adv320B0Span5p48_0_1.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p48_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_2_valid : leaf_adv320B0Span5p48_0_2.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p48_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_3_valid : leaf_adv320B0Span5p48_0_3.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p48_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_4_valid : leaf_adv320B0Span5p48_0_4.Valid model_adv320B0Span5p48_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p48_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_5_valid : leaf_adv320B0Span5p48_0_5.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p48_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_6_valid : leaf_adv320B0Span5p48_0_6.Valid model_adv320B0Span5p48_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p48_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_7_valid : leaf_adv320B0Span5p48_0_7.Valid model_adv320B0Span5p48_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p48_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_0_8_valid : leaf_adv320B0Span5p48_0_8.Valid model_adv320B0Span5p48_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p48_0_8 (by decide +kernel)

private theorem valid_adv320B0Span5p48_0 : tree_adv320B0Span5p48_0.Valid model_adv320B0Span5p48_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p48_0_0_valid,leaf_adv320B0Span5p48_0_1_valid⟩,⟨leaf_adv320B0Span5p48_0_2_valid,leaf_adv320B0Span5p48_0_3_valid⟩⟩,⟨leaf_adv320B0Span5p48_0_4_valid,⟨leaf_adv320B0Span5p48_0_5_valid,leaf_adv320B0Span5p48_0_6_valid⟩⟩⟩,⟨leaf_adv320B0Span5p48_0_7_valid,leaf_adv320B0Span5p48_0_8_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p48_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p48_0.orders model_adv320B0Span5p48_0.signs := by
    simpa only [model_adv320B0Span5p48_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p48_0.orders model_adv320B0Span5p48_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p48_0.orders model_adv320B0Span5p48_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p48_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p48_0_0_valid
    · exact cap_adv320B0Span5p48_0_1_valid
    · exact cap_adv320B0Span5p48_0_2_valid
    · exact cap_adv320B0Span5p48_0_3_valid
    · exact cap_adv320B0Span5p48_0_4_valid
    · exact cap_adv320B0Span5p48_0_5_valid
    · exact cap_adv320B0Span5p48_0_6_valid
    · exact cap_adv320B0Span5p48_0_7_valid
  have hExtra : model_adv320B0Span5p48_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p48_0.extra.bound := by
    simp only [model_adv320B0Span5p48_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p48_0.signs i (model_adv320B0Span5p48_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p48_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p48_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p48_0 valid_adv320B0Span5p48_0
private def model_adv320B0Span5p48_1 : ChartReplay 64 43 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 758506777769985110260944700964687718281514430722701735591769296994160146975895426371242442046679734215131759553242642249598915089629752344184131654484532865754247050679190514946293373156611522857304894805334834979707351053991611481607249147578893201495227870778672329425702983709206387286851711920138308204383990869540014213304871360635910656793898550477663982680048270745027764505838933058012042001369708443504244642379957085203371329477505117752333041872815007595268098765790429435600416606563915144825477499772629412818832796829641588931773615274553099762223372629730322416061146403815104922641121412528918586212514687154160499481315061526042329409713408165469828628145645796815034746628250235436165030214808457213894162629977040460361887737730853677139470455212303592359773162110433882569145590965228173597889974730422422983907696825089570196695935663868827017599367458031919286463521325833934347927472280386379971647441560164006947626043416869344651844252410845892569226188560783880909439345025635107250321377299320039238396719860307158391876546215798598842589083989582104191075943064503933453021548672740073 j.val
  caps := ![cap_adv320B0Span5p48_0_0,cap_adv320B0Span5p48_0_1,cap_adv320B0Span5p48_0_3,cap_adv320B0Span5p48_0_4,cap_adv320B0Span5p48_0_5,cap_adv320B0Span5p48_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p48_1_0 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 488087014227059559792314710782960106273705792345048678606951460088830216447885372457756410518617887022972722789975827162046316930076111057509343224387877390605420136257200014568996086973044826134358689147137283284574515441241811497786953519874304 (-1987098921016420884939/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_1 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 3362581169725417436398012090948128158523389712709957668107530750851894232050518112126720658846474649458457843983978531112427826707376966597669537912061484684700965114085450831284523820209926471731973844028860634726132770534378064431148520572657794 (-968227647224760057/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_2 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 574678005934025251368732398437201410237837689135256885709483586010028953563562576158333612154883723906940991336041233546720906371018242610451324755163231635872871721394170151709065437094984632892556138337730737091314876535040213603368724466692226 (-124265655856498570341/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_3 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 504659921302148807172296837659786024360342186613760846508979999492366989066131849100194633725604932225843958140593755181032533058375999947659071472284902682442986798776542070151797963143289395053342655188410461240359380906261847185764488843837570 (-1953340547322809160789/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_4 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 1224311161389473129698274775224160277343096879694230112001993643447661098322700558128353873447796401710627459581404246977482924536406594581817860303709233587538871589300515255544451042317134082240261831830555682689007265389652298569198887360041090 (-973676657892329580939/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_5 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2511477031718407900583660524898986205231813022894065285150565706139333217399205491774779955290910442590182998711049351481255681104273828418491671216709580708365846253814753971352740098202452611353262305176240813187427839903205362020662993712046210 (-1952576552613585290589/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_6 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 588556045394838876249421154753517512911074177966085622320866174640854875049694962537569724178762596732034814861699963186401737060244180723969219815390066614692902037665752027789767197925245296156885975743172427575068278156036630744668198582935682 (-3955709999042157921/1000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_7 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2895129342709808549465920157600962299005874442567208053786254958809913192126391689840697271687929607303614442677774105037903230128556234361757166543760857106853698437473452573202032820352208393622636515154486806822815715530557737453936701376958594 (-61966246477262082441/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p48_1_8 : ReplayLeaf 43 6 := (decodeReplayLeaf 16 2008077522144241988397815643805834356504096607308807616243203547255661054255878040753838632210183842017738955208728830180087354120808485080127327321271597756636819490866429580760670166425119717049764332023475538062475899505753143684818584690049154 (-1978999444336412085909/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p48_1 : ChartTree 43 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_1_0)
          (.leaf leaf_adv320B0Span5p48_1_1))
        (.leaf leaf_adv320B0Span5p48_1_2))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_1_3)
          (.leaf leaf_adv320B0Span5p48_1_4))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p48_1_5)
          (.leaf leaf_adv320B0Span5p48_1_6))))
    (.split 1 true
      (.leaf leaf_adv320B0Span5p48_1_7)
      (.leaf leaf_adv320B0Span5p48_1_8))

private theorem support_adv320B0Span5p48_1 : ∀ j, ((model_adv320B0Span5p48_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p48_1_0_valid : leaf_adv320B0Span5p48_1_0.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p48_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_1_valid : leaf_adv320B0Span5p48_1_1.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p48_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_2_valid : leaf_adv320B0Span5p48_1_2.Valid model_adv320B0Span5p48_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p48_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_3_valid : leaf_adv320B0Span5p48_1_3.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p48_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_4_valid : leaf_adv320B0Span5p48_1_4.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p48_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_5_valid : leaf_adv320B0Span5p48_1_5.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p48_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_6_valid : leaf_adv320B0Span5p48_1_6.Valid model_adv320B0Span5p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p48_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_7_valid : leaf_adv320B0Span5p48_1_7.Valid model_adv320B0Span5p48_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p48_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p48_1_8_valid : leaf_adv320B0Span5p48_1_8.Valid model_adv320B0Span5p48_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p48_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p48_1_8 (by decide +kernel)

private theorem valid_adv320B0Span5p48_1 : tree_adv320B0Span5p48_1.Valid model_adv320B0Span5p48_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p48_1_0_valid,leaf_adv320B0Span5p48_1_1_valid⟩,leaf_adv320B0Span5p48_1_2_valid⟩,⟨⟨leaf_adv320B0Span5p48_1_3_valid,leaf_adv320B0Span5p48_1_4_valid⟩,⟨leaf_adv320B0Span5p48_1_5_valid,leaf_adv320B0Span5p48_1_6_valid⟩⟩⟩,⟨leaf_adv320B0Span5p48_1_7_valid,leaf_adv320B0Span5p48_1_8_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p48_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p48_1.orders model_adv320B0Span5p48_1.signs := by
    simpa only [model_adv320B0Span5p48_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p48_1.orders model_adv320B0Span5p48_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p48_1.orders model_adv320B0Span5p48_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p48_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p48_0_0_valid
    · exact cap_adv320B0Span5p48_0_1_valid
    · exact cap_adv320B0Span5p48_0_3_valid
    · exact cap_adv320B0Span5p48_0_4_valid
    · exact cap_adv320B0Span5p48_0_5_valid
    · exact cap_adv320B0Span5p48_0_2_valid
  have hExtra : model_adv320B0Span5p48_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p48_1.extra.bound := by
    simp only [model_adv320B0Span5p48_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p48_1.signs i (model_adv320B0Span5p48_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p48_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p48_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p48_1 valid_adv320B0Span5p48_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p48_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p48_1 p ha hb X h

#print axioms solution
