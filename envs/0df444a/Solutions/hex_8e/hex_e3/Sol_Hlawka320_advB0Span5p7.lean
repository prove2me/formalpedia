-- Prove2me | solution 1 for Hlawka320.advB0Span5p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:06:24.002791+00:00
-- url     : https://prove2.me/submissions/e0de1ed8-3abc-476d-baa4-460095bdac21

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
private def cap_adv320B0Span5p7_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_0_valid : cap_adv320B0Span5p7_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_1_valid : cap_adv320B0Span5p7_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_2_valid : cap_adv320B0Span5p7_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_3_valid : cap_adv320B0Span5p7_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_4_valid : cap_adv320B0Span5p7_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(9956093/25000000:ℚ),(14659007/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_5_valid : cap_adv320B0Span5p7_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_6_valid : cap_adv320B0Span5p7_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_7_valid : cap_adv320B0Span5p7_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p7_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(35522297/100000000:ℚ),(50330731/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p7_0_8_valid : cap_adv320B0Span5p7_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p7_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p7_0 : ChartReplay 64 52 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 74033042227919521988125403260366138207468935023417724482902935574923675359051608575404905117710977513308148096564137192086409268516726460408211824070384985108731986068056901580335708603562412583118276501977749014987066466963584388933420405347203295351177343912281426056257420910959684124315868617586825071596188656666620914396345285499244355667865753066283219347666064715714015051873064790449417615028832400848539679817767302532059968474284080210093462720701909662655974543816937507616673509228833486067872881076044152494900918037094327211888341507741297884904036847333321581318728390543759729111559549819860569077451654896740173584915828644387181856081629777731032320817306430296047501189891506641983198586708210595732669486601882054887518622263387385990403694853939236672516131174543584266784777944347748066471075961229127898682260392858037694815221148176809320351924352349586956022236855549800091235047298840624237251789725255450714306697908642472063040258289411477279545345608303633397191602711380907378075553443236220225879080311532248633510847404272656418977214745092811517023634960154769150653800678108521657202647469764889678483616855798186155203848650171089864714712091837071512083804796114630166495323522192448416384303530954085597062179357738397757840425199419341131905370042208147161013005550714265584333809107863747851603474282672050 j.val
  caps := ![cap_adv320B0Span5p7_0_0,cap_adv320B0Span5p7_0_1,cap_adv320B0Span5p7_0_2,cap_adv320B0Span5p7_0_3,cap_adv320B0Span5p7_0_4,cap_adv320B0Span5p7_0_5,cap_adv320B0Span5p7_0_6,cap_adv320B0Span5p7_0_7,cap_adv320B0Span5p7_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p7_0_0 : ReplayLeaf 52 9 := (decodeReplayLeaf 12 10175496026935243325804203119874820612735206146843296198601183919805976057169352388489312994090871310458153768385682805784746543191362235762084175576058325045221513053608196755795149056 (-7762342028736170343/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_1 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 1538548426304271139282122938147847666990322635641652981498700476874135962165643653707773207448906853989602431329882074552757117250241688927302895246119454094505493273312228558745350066888129388787175135670844125534983471914067907556537718493614210 (-120954587143029269097/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_2 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 1574764131786712545841117392545648758341268877145739501827969722861688718973116736389357764685389396787112800149817085250291894539922459000752898698972114231313655734226676758891390636666003981414399240426533110191479040960018486590107554461450496 (-7559024260582200267/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_3 : ReplayLeaf 52 9 := (decodeReplayLeaf 13 67558635220746733789454409530854073908954997801992527043262571765537400195888831352911815545053273152744118845064585390717661024301470865191387983850450056007849627625580444486331675685716938230362241 (-119178981632575972077/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_4 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 1006852858874072230613815291314576586740185757521821182450767371284623530117438189490656472370586589281820004226516087196692193995918365309206552695366287826260124304846533415726580033070521906218734813186959611874487736383530288117813328369877248 (-985088829283774647/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_5 : ReplayLeaf 52 9 := (decodeReplayLeaf 12 4526436859562445421918905301163540696579469303686466161389433605982659109324431431423568568882349950869554007250356261666761380564587372391452083629378000550221897515922653128115814658 (-120338377901830976703/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_6 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2486701607342140467942351456670921528667388882304087234674133429249194503815103783125163716810122758975313588759781345057551379382349070311605836102387145647151810682371517759190403791728819683063843051643554819231075221514124447140790666542121216 (-19508647064292747/5000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_7 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2375335738244466116180884718528388065240815208135840712844968824871471709073997024405260678877932733667562056373398212418837432312288872557020776163623138766056106351562567448456844128499327212446937272014612624648565509129219470027352408099893377 (-30415177750052515983/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_8 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 1030880423756601873842598315186399447687325822264605718235405536627186100633736678520543381322076044694803248552039178793737406611723300733563838118498842565384319530396028883482855194310525320628862219385714780565617080071356518895583463358529795 (-984909571642955484501/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_9 : ReplayLeaf 52 9 := (decodeReplayLeaf 12 4526436859562445421918905301163540696579469303686466161389433605982659109324431431423568785818533286586984250494748294511898019901765424238999031375791294994412797112224011235575398659 (-120338377901830976703/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_10 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2453516957217276511540691500949756717778953030194454219038323701226240349832526746852342874908386700813800287827565467063136405919431970522800533485202412725813109223078515883476476246412879144744964339291069165309146348899755270711395716382261508 (-121932362512556676333/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_11 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2365282247858742706411023068952865272573492833027035100930972602889435882760407284563386405111349049055268450169800872432674847413183282652265584926408139775614351189189777066662381419154095493464949884346480115365023247653696561356981062534365444 (-3893314599218127/1000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_12 : ReplayLeaf 52 9 := (decodeReplayLeaf 11 2747293064016435846859333053153371068961457218909411514728295429284032981224947334423771559968964825915997679379867354509901758013671996189951054428969754897123077980419 (-120641153492079457953/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_13 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2365504792840439840985691781645284785019683039291019578504057098189544052091985051406743102317160662666666803835414028733943776061096902836771953789768832309756263616929212090623262729062464454033317264472826677883540069146170871194659185859936387 (-1579408182868011/400000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_14 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2296908974849551602785828084857190763375416392915864129028546810392208242024241590734405937936029522615221203997933429711331643843812336741247111088810401829453490873414405737999370982457087748098107077928052352071882260180829161742867342014742788 (-49339033906547205027/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_15 : ReplayLeaf 52 9 := (decodeReplayLeaf 12 12491436173202221564194840131707756107485154374980894890993670495229991949546856056893901463717050854311146140689057988466808277429432638399464979717113619616598437872637087757428785413 (-9887963969553447/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_16 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2332985459483776296464159488748184804528084325093908262764433021037171792024152493231027507858211983353486491811675464614657826633671950200443782346459712813171442108820887457905727987162476513486002484135895147158378610407092219854816382028546309 (-987183188774418273/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_17 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 2314588043006420269029841704141539229442193758492315050209865720543498100757534618965768727843136154408874520300855980409197922530858763585380431041468274893028251887415135199811337780337861885951219376631858013129763206003052772037212586994499848 (-246502645101882927/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p7_0_18 : ReplayLeaf 52 9 := (decodeReplayLeaf 12 3822099457566098912832643821330679075242625284018296705888816518947379607926062213292924120918019714427174189870911106470710474194180985845443845882018063756784005599084909377264222472 (-30694499205789997407/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p7_0 : ChartTree 52 9 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B0Span5p7_0_0)
          (.leaf leaf_adv320B0Span5p7_0_1))
        (.split 0 true
          (.leaf leaf_adv320B0Span5p7_0_2)
          (.leaf leaf_adv320B0Span5p7_0_3)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B0Span5p7_0_4)
          (.leaf leaf_adv320B0Span5p7_0_5))
        (.split 0 true
          (.leaf leaf_adv320B0Span5p7_0_6)
          (.leaf leaf_adv320B0Span5p7_0_7))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p7_0_8)
          (.leaf leaf_adv320B0Span5p7_0_9))
        (.split 1 true
          (.leaf leaf_adv320B0Span5p7_0_10)
          (.leaf leaf_adv320B0Span5p7_0_11)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p7_0_12)
          (.leaf leaf_adv320B0Span5p7_0_13))
        (.split 1 true
          (.leaf leaf_adv320B0Span5p7_0_14)
          (.split 0 true
            (.split 1 false
              (.leaf leaf_adv320B0Span5p7_0_15)
              (.leaf leaf_adv320B0Span5p7_0_16))
            (.split 1 false
              (.leaf leaf_adv320B0Span5p7_0_17)
              (.leaf leaf_adv320B0Span5p7_0_18))))))

private theorem support_adv320B0Span5p7_0 : ∀ j, ((model_adv320B0Span5p7_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p7_0_0_valid : leaf_adv320B0Span5p7_0_0.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span5p7_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_1_valid : leaf_adv320B0Span5p7_0_1.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p7_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_2_valid : leaf_adv320B0Span5p7_0_2.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p7_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_3_valid : leaf_adv320B0Span5p7_0_3.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p7_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_4_valid : leaf_adv320B0Span5p7_0_4.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span5p7_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_5_valid : leaf_adv320B0Span5p7_0_5.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p7_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_6_valid : leaf_adv320B0Span5p7_0_6.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p7_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_7_valid : leaf_adv320B0Span5p7_0_7.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p7_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_8_valid : leaf_adv320B0Span5p7_0_8.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p7_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_9_valid : leaf_adv320B0Span5p7_0_9.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p7_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_10_valid : leaf_adv320B0Span5p7_0_10.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p7_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_11_valid : leaf_adv320B0Span5p7_0_11.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p7_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_12_valid : leaf_adv320B0Span5p7_0_12.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p7_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_13_valid : leaf_adv320B0Span5p7_0_13.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p7_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_14_valid : leaf_adv320B0Span5p7_0_14.Valid model_adv320B0Span5p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span5p7_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_15_valid : leaf_adv320B0Span5p7_0_15.Valid model_adv320B0Span5p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p7_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_16_valid : leaf_adv320B0Span5p7_0_16.Valid model_adv320B0Span5p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p7_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_17_valid : leaf_adv320B0Span5p7_0_17.Valid model_adv320B0Span5p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p7_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p7_0_18_valid : leaf_adv320B0Span5p7_0_18.Valid model_adv320B0Span5p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p7_0_18 (by decide +kernel)

private theorem valid_adv320B0Span5p7_0 : tree_adv320B0Span5p7_0.Valid model_adv320B0Span5p7_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p7_0_0_valid,leaf_adv320B0Span5p7_0_1_valid⟩,⟨leaf_adv320B0Span5p7_0_2_valid,leaf_adv320B0Span5p7_0_3_valid⟩⟩,⟨⟨leaf_adv320B0Span5p7_0_4_valid,leaf_adv320B0Span5p7_0_5_valid⟩,⟨leaf_adv320B0Span5p7_0_6_valid,leaf_adv320B0Span5p7_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p7_0_8_valid,leaf_adv320B0Span5p7_0_9_valid⟩,⟨leaf_adv320B0Span5p7_0_10_valid,leaf_adv320B0Span5p7_0_11_valid⟩⟩,⟨⟨leaf_adv320B0Span5p7_0_12_valid,leaf_adv320B0Span5p7_0_13_valid⟩,⟨leaf_adv320B0Span5p7_0_14_valid,⟨⟨leaf_adv320B0Span5p7_0_15_valid,leaf_adv320B0Span5p7_0_16_valid⟩,⟨leaf_adv320B0Span5p7_0_17_valid,leaf_adv320B0Span5p7_0_18_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p7_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p7_0.orders model_adv320B0Span5p7_0.signs := by
    simpa only [model_adv320B0Span5p7_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p7_0.orders model_adv320B0Span5p7_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p7_0.orders model_adv320B0Span5p7_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p7_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p7_0_0_valid
    · exact cap_adv320B0Span5p7_0_1_valid
    · exact cap_adv320B0Span5p7_0_2_valid
    · exact cap_adv320B0Span5p7_0_3_valid
    · exact cap_adv320B0Span5p7_0_4_valid
    · exact cap_adv320B0Span5p7_0_5_valid
    · exact cap_adv320B0Span5p7_0_6_valid
    · exact cap_adv320B0Span5p7_0_7_valid
    · exact cap_adv320B0Span5p7_0_8_valid
  have hExtra : model_adv320B0Span5p7_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p7_0.extra.bound := by
    simp only [model_adv320B0Span5p7_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p7_0.signs i (model_adv320B0Span5p7_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p7_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p7_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p7_0 valid_adv320B0Span5p7_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p7_0 p ha hb X h

#print axioms solution
