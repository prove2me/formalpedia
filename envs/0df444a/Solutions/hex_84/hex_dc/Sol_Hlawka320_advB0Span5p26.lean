-- Prove2me | solution 1 for Hlawka320.advB0Span5p26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:00:10.923176+00:00
-- url     : https://prove2.me/submissions/1ee01cb0-9b90-4a67-95b0-3d049302a4d9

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
private def cap_adv320B0Span5p26_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_0_valid : cap_adv320B0Span5p26_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_1_valid : cap_adv320B0Span5p26_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_2_valid : cap_adv320B0Span5p26_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_3_valid : cap_adv320B0Span5p26_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_4_valid : cap_adv320B0Span5p26_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_5_valid : cap_adv320B0Span5p26_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_6_valid : cap_adv320B0Span5p26_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_7_valid : cap_adv320B0Span5p26_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p26_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p26_0_8_valid : cap_adv320B0Span5p26_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p26_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p26_0 : ChartReplay 64 39 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 32657346647332821658963480190106150950916997080119324634882867014002650753663698968301740004278378383052864136164959350021230672726439016805457656231232889297544543354759925521947307129134097099529940837608805847454372455414631132066753761358946377710349130226946139252365219374915406545259051413291587008581857016643593113878359620213501127706032442421528230053247835421713702078706822770829696049637188305188043359452801416641953137606299614833510312914950881060359630730159582507858140144459317095601041336572882067789065499080672838593751927208201235694201997023063050526347706561483577944355837819842341440041126813087716138626701859700262240656875744522892920668622451552759267921233831783108812303544110419210683743695762666214450821751633954479101625793398298009759962546585885802181011366230112802539930145775986783698124482825758524998790186815636622706581557961565352939144276466429319702075095839406730486689107643248026851744822426708170242211353322973277988979099546422237172147255284467641800005 j.val
  caps := ![cap_adv320B0Span5p26_0_0,cap_adv320B0Span5p26_0_1,cap_adv320B0Span5p26_0_2,cap_adv320B0Span5p26_0_3,cap_adv320B0Span5p26_0_4,cap_adv320B0Span5p26_0_5,cap_adv320B0Span5p26_0_6,cap_adv320B0Span5p26_0_7,cap_adv320B0Span5p26_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p26_0_0 : ReplayLeaf 39 9 := (decodeReplayLeaf 15 71323509247278137926005964307584834084385626078124037558712917276142290623491752146156580025507920761158370349883372999365554007083461796908053183040214815819676368431349310988720537868274305123537546478348195586508341523282948352 (-197378916919881708861/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_1 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1372741475228556180878756351037180557328791486088447246169748887598239441022336956691353423562306058657942709604190808870999141514825656598095659228186476796658275600137826790393294922872451917498426238285010813914293724991970744420009564003668098 (-943162836910259367549/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_2 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 555397858952255426220595549297138828180024149047661010963694507113287823942117834850986935352405147787440817738275836301720226470205745626017873373191849467458047693402567308249062898753218369679848255707395355100078405359062732173699870886433026 (-39709232922804939/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_3 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1153249350170330889836786668003706608723413773217310325415312048681106792461005439744345268331061337096641395830413720289876967725197270861693983629817349847474745422232882406843545226170070430974024246437740454260573830089680186634330215628730496 (-244322322672576298461/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_4 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1207561838448157834033546201197577770505573377467657352548582071363957840425533688769149938396693627064437016559886135080024613525679491957536390072317224290352111385982932851595550969724839870570577256893073630248005213372992809420946373491486848 (-978186424719999029091/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_5 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 2884892169364004160354457794489868789836091010519138050537529371512784104621787992228734147925005501973328584557796518779217133535245884815481476290135762747217606933571948648792713316205281538494969297169654911024285683547104045807191281293217920 (-41534051675501113179/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_6 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 599978275977568043745409648830333877497415523156661169911755811944609948843652150152654588851111914076283091339391771539728713454177613090501534165934325765167924171854294849149346938741696270178991087404331467459237488625405351276728624170520838 (-490325347951629390807/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_7 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 2365707255638044832687439450458478917021924757621436091517833521403092274631047706193955701932316793933726150866561361694474395222784916980095346559039541859062462891709513718709799737938280438176203352748752080960687438323425033725681211701354626 (-78154120440495949533/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_8 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 673801791236902753542472571610381007523499188265322695455328147447062197075557104062804780902318595338308971328373956479518056932176101145574959007918491666820307978020547923079392867874458427364026356550380677671507930745693293850632457869402374 (-1970936269673153658333/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_9 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 2112938977585023666656249561068741610073038766942955860661469324794328740008046813311051911482231019377958719179825157624958545650058887166751540799974719000918237773310382410353495369192103365581360515446348322617418677288709494861274469579755650 (-477451249944799093161/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_0_10 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3207380555153932794627736485342767796177517021227096042489024689875215500848256327132635811984020948969970552038676518902496326862473934328232828712985911291347540955744441555914434890925725446228981289030001158864406680690004984015655378034331776 (-1847077850193093680499/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p26_0 : ChartTree 39 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B0Span5p26_0_0)
          (.leaf leaf_adv320B0Span5p26_0_1))
        (.leaf leaf_adv320B0Span5p26_0_2))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p26_0_3)
          (.leaf leaf_adv320B0Span5p26_0_4))
        (.leaf leaf_adv320B0Span5p26_0_5)))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p26_0_6)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p26_0_7)
            (.leaf leaf_adv320B0Span5p26_0_8)))
        (.leaf leaf_adv320B0Span5p26_0_9))
      (.leaf leaf_adv320B0Span5p26_0_10))

private theorem support_adv320B0Span5p26_0 : ∀ j, ((model_adv320B0Span5p26_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p26_0_0_valid : leaf_adv320B0Span5p26_0_0.Valid model_adv320B0Span5p26_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p26_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_1_valid : leaf_adv320B0Span5p26_0_1.Valid model_adv320B0Span5p26_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p26_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_2_valid : leaf_adv320B0Span5p26_0_2.Valid model_adv320B0Span5p26_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p26_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_3_valid : leaf_adv320B0Span5p26_0_3.Valid model_adv320B0Span5p26_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span5p26_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_4_valid : leaf_adv320B0Span5p26_0_4.Valid model_adv320B0Span5p26_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span5p26_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_5_valid : leaf_adv320B0Span5p26_0_5.Valid model_adv320B0Span5p26_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p26_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_6_valid : leaf_adv320B0Span5p26_0_6.Valid model_adv320B0Span5p26_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p26_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_7_valid : leaf_adv320B0Span5p26_0_7.Valid model_adv320B0Span5p26_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p26_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_8_valid : leaf_adv320B0Span5p26_0_8.Valid model_adv320B0Span5p26_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p26_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_9_valid : leaf_adv320B0Span5p26_0_9.Valid model_adv320B0Span5p26_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span5p26_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_0_10_valid : leaf_adv320B0Span5p26_0_10.Valid model_adv320B0Span5p26_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p26_0_10 (by decide +kernel)

private theorem valid_adv320B0Span5p26_0 : tree_adv320B0Span5p26_0.Valid model_adv320B0Span5p26_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p26_0_0_valid,leaf_adv320B0Span5p26_0_1_valid⟩,leaf_adv320B0Span5p26_0_2_valid⟩,⟨⟨leaf_adv320B0Span5p26_0_3_valid,leaf_adv320B0Span5p26_0_4_valid⟩,leaf_adv320B0Span5p26_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p26_0_6_valid,⟨leaf_adv320B0Span5p26_0_7_valid,leaf_adv320B0Span5p26_0_8_valid⟩⟩,leaf_adv320B0Span5p26_0_9_valid⟩,leaf_adv320B0Span5p26_0_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p26_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p26_0.orders model_adv320B0Span5p26_0.signs := by
    simpa only [model_adv320B0Span5p26_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p26_0.orders model_adv320B0Span5p26_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p26_0.orders model_adv320B0Span5p26_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p26_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p26_0_0_valid
    · exact cap_adv320B0Span5p26_0_1_valid
    · exact cap_adv320B0Span5p26_0_2_valid
    · exact cap_adv320B0Span5p26_0_3_valid
    · exact cap_adv320B0Span5p26_0_4_valid
    · exact cap_adv320B0Span5p26_0_5_valid
    · exact cap_adv320B0Span5p26_0_6_valid
    · exact cap_adv320B0Span5p26_0_7_valid
    · exact cap_adv320B0Span5p26_0_8_valid
  have hExtra : model_adv320B0Span5p26_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p26_0.extra.bound := by
    simp only [model_adv320B0Span5p26_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p26_0.signs i (model_adv320B0Span5p26_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p26_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p26_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p26_0 valid_adv320B0Span5p26_0
private def model_adv320B0Span5p26_1 : ChartReplay 64 43 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 703883882710937907974237908272194749708953915270102759134700317833780005134664185613371699170551823583985785888833321070125456955508495154412779848077732338789291923085768435379820744559500018628483560421161544101706876525692730386264377642184571376783382278935316671542047560113558392605253909976575807032481939083933206634106808500321832404766954230947656662444570882122115368107742669764672477954721925261251939796713092325251730669749905756757369641410714837862224237417109465887984756590923263037670787827532187327236233897614715668995605254257827920548970959885755755456085241389515575725305067051186967679074221629154476951442279050409904766139968850409263600595184319813445430911162574023911429668927059968354912537037802944433300368893568912442032125059404520132255557588556106639235472309107019381531644411186782763307926031560961176499332762218179856494593526716382175951761891925614069732398084537603190860787716605171860665544816769278653054386668502640553317990416574318847643717191809371104973611040751403580621858226965458893897201039423172093714788349940520816248072772752242406741833678622689424 j.val
  caps := ![cap_adv320B0Span5p26_0_0,cap_adv320B0Span5p26_0_3,cap_adv320B0Span5p26_0_6,cap_adv320B0Span5p26_0_1,cap_adv320B0Span5p26_0_2,cap_adv320B0Span5p26_0_7,cap_adv320B0Span5p26_0_4,cap_adv320B0Span5p26_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p26_1_0 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 640056585101843252432091111090019734697604379218798690904497988384893051857346958573319891252958276121131230580456884322391704717545336426771511204351484810956956398978778220581492999093230620081260730537834958126114400683663963812127777355399424 (-123184038967101757263/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_1 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 3449339278544107891726788861446159113150564334012102272192344001527325708891216933733198046272344784888535697403824126522930197349601709297124572468903926544833563779402611656690044446081085411221829974911049954513431216806727096787337867477680257 (-993208958288211457287/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_2 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 2699730524988913145430731102120938177090327293919425682100049522884702474498663075010500221275716668729252663132486749294452791613042252274444639359147043568982942879455941504470226519156439962429757765821018887921485823805368597706126564290625666 (-120476085585727402749/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_3 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 1387815146980432935400182703916219214315962779723972258253364741502845069508711198148947320000276019671807329682722615201109381539960107528084068015497663850420584724619331641361074892773716673992980263380394701667317096829609383322362841906741378 (-248444475098719602627/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_4 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 2724814266891906796595814852811891318926471123291384857956550599327999326023708920156000477907508929871752429618721854261708726913849676141005745236257953703785046381523923762971517880451915327139357453895631256621059731467273034990012457562402946 (-75880759923662906919/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_5 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 2701853323849324431360747768585342728678723970077697017324969238379657865032257359839003328828283268008797895593852996314818651407434050477138186456683555900161241060520576280692936102859172674924113772268760463358856141408942342323344893746167938 (-61666366025467024503/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_6 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 3359944464908910109925368976195935822473382265511249710621364168648773757304730786075286444923227884911413953931496675332820499472228917533112383550029003131040362384816852788046479073718896951383704871710730723344391660438904896629478802468630790 (-386987374081859871411/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_7 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 2923364086089377362337874438469310315409457687497585489244106467168126580417605393277968141286095640341282844398204996811946963204043679025755052573056276451045482531886662458145556169681569904666794047896105827038869982007466485253948153343631490 (-98381284971535527/25000000000000000:ℚ) true)
private def leaf_adv320B0Span5p26_1_8 : ReplayLeaf 43 8 := (decodeReplayLeaf 16 3265512747777612382003559822138006031057405036107921385650613777394886823802185822712354246726383912549254972877270561957362350282294490899732827996521482656979759143631356839576106417426986177135002447521821400136583416187072876039505266784444546 (-75222206894068193283/20000000000000000000:ℚ) true)

private def tree_adv320B0Span5p26_1 : ChartTree 43 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p26_1_0)
            (.leaf leaf_adv320B0Span5p26_1_1))
          (.leaf leaf_adv320B0Span5p26_1_2))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p26_1_3)
          (.leaf leaf_adv320B0Span5p26_1_4)))
      (.leaf leaf_adv320B0Span5p26_1_5))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B0Span5p26_1_6)
        (.leaf leaf_adv320B0Span5p26_1_7))
      (.leaf leaf_adv320B0Span5p26_1_8))

private theorem support_adv320B0Span5p26_1 : ∀ j, ((model_adv320B0Span5p26_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p26_1_0_valid : leaf_adv320B0Span5p26_1_0.Valid model_adv320B0Span5p26_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p26_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_1_valid : leaf_adv320B0Span5p26_1_1.Valid model_adv320B0Span5p26_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p26_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_2_valid : leaf_adv320B0Span5p26_1_2.Valid model_adv320B0Span5p26_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p26_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_3_valid : leaf_adv320B0Span5p26_1_3.Valid model_adv320B0Span5p26_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv320B0Span5p26_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_4_valid : leaf_adv320B0Span5p26_1_4.Valid model_adv320B0Span5p26_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span5p26_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_5_valid : leaf_adv320B0Span5p26_1_5.Valid model_adv320B0Span5p26_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p26_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_6_valid : leaf_adv320B0Span5p26_1_6.Valid model_adv320B0Span5p26_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p26_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_7_valid : leaf_adv320B0Span5p26_1_7.Valid model_adv320B0Span5p26_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p26_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p26_1_8_valid : leaf_adv320B0Span5p26_1_8.Valid model_adv320B0Span5p26_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p26_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p26_1_8 (by decide +kernel)

private theorem valid_adv320B0Span5p26_1 : tree_adv320B0Span5p26_1.Valid model_adv320B0Span5p26_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p26_1_0_valid,leaf_adv320B0Span5p26_1_1_valid⟩,leaf_adv320B0Span5p26_1_2_valid⟩,⟨leaf_adv320B0Span5p26_1_3_valid,leaf_adv320B0Span5p26_1_4_valid⟩⟩,leaf_adv320B0Span5p26_1_5_valid⟩,⟨⟨leaf_adv320B0Span5p26_1_6_valid,leaf_adv320B0Span5p26_1_7_valid⟩,leaf_adv320B0Span5p26_1_8_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p26_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p26_1.orders model_adv320B0Span5p26_1.signs := by
    simpa only [model_adv320B0Span5p26_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p26_1.orders model_adv320B0Span5p26_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p26_1.orders model_adv320B0Span5p26_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p26_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p26_0_0_valid
    · exact cap_adv320B0Span5p26_0_3_valid
    · exact cap_adv320B0Span5p26_0_6_valid
    · exact cap_adv320B0Span5p26_0_1_valid
    · exact cap_adv320B0Span5p26_0_2_valid
    · exact cap_adv320B0Span5p26_0_7_valid
    · exact cap_adv320B0Span5p26_0_4_valid
    · exact cap_adv320B0Span5p26_0_5_valid
  have hExtra : model_adv320B0Span5p26_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p26_1.extra.bound := by
    simp only [model_adv320B0Span5p26_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p26_1.signs i (model_adv320B0Span5p26_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p26_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p26_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p26_1 valid_adv320B0Span5p26_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p26_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p26_1 p ha hb X h

#print axioms solution
