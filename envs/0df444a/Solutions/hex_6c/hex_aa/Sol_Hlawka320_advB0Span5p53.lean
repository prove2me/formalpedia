-- Prove2me | solution 1 for Hlawka320.advB0Span5p53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:02:41.987214+00:00
-- url     : https://prove2.me/submissions/a2c7dbf9-47a9-471e-9ac6-407d78b42c27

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
private def cap_adv320B0Span5p53_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p53_0_0_valid : cap_adv320B0Span5p53_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p53_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p53_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p53_0_1_valid : cap_adv320B0Span5p53_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p53_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p53_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p53_0_2_valid : cap_adv320B0Span5p53_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p53_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p53_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p53_0_3_valid : cap_adv320B0Span5p53_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p53_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p53_0 : ChartReplay 64 12 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 25704052598045319741607696000278909483318095831254243638860650369024529425273771046440841577839260123144910255618183826905607174805780924180979003654871888816024720464883963208754050733116992670389211279877410609516040634440858065285401449337747960019462908629815724909234357613634058905621669719693399298637356 j.val
  caps := ![cap_adv320B0Span5p53_0_0,cap_adv320B0Span5p53_0_1,cap_adv320B0Span5p53_0_2,cap_adv320B0Span5p53_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p53_0_0 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3400184994321810480631132663397618489886517207171747341625334827648108593292215479035147189675302814310739541306502630699074440337204795491268686323815552415870345525916049808243837401677632156547451727644296734138496848627480457158828216258642048 (-993622633057475303931/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p53_0_1 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3180909475544928901823456858115911752118053132546948227525758384555399913893994474340039612170918729958043611118930260568802408367099834264210790201943571426261856223668115998741515764560529541040993831041774540711629968476259993820560938536927362 (-3899387152055916831/1000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p53_0_2 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3364626895715880011269023918717625723425849671809207017272931649392287013092386472876713362755704194161213113560820515683077088092998552190887394979401848082748025127257965907165476333273397799898271851230346064144634902285673864104920680998269187 (-1937633408005984065087/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p53_0 : ChartTree 12 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p53_0_0)
      (.leaf leaf_adv320B0Span5p53_0_1))
    (.leaf leaf_adv320B0Span5p53_0_2)

private theorem support_adv320B0Span5p53_0 : ∀ j, ((model_adv320B0Span5p53_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p53_0_0_valid : leaf_adv320B0Span5p53_0_0.Valid model_adv320B0Span5p53_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p53_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p53_0_1_valid : leaf_adv320B0Span5p53_0_1.Valid model_adv320B0Span5p53_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p53_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p53_0_2_valid : leaf_adv320B0Span5p53_0_2.Valid model_adv320B0Span5p53_0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p53_0_2 (by decide +kernel)

private theorem valid_adv320B0Span5p53_0 : tree_adv320B0Span5p53_0.Valid model_adv320B0Span5p53_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p53_0_0_valid,leaf_adv320B0Span5p53_0_1_valid⟩,leaf_adv320B0Span5p53_0_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p53_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p53_0.orders model_adv320B0Span5p53_0.signs := by
    simpa only [model_adv320B0Span5p53_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p53_0.orders model_adv320B0Span5p53_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p53_0.orders model_adv320B0Span5p53_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p53_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p53_0_0_valid
    · exact cap_adv320B0Span5p53_0_1_valid
    · exact cap_adv320B0Span5p53_0_2_valid
    · exact cap_adv320B0Span5p53_0_3_valid
  have hExtra : model_adv320B0Span5p53_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p53_0.extra.bound := by
    simp only [model_adv320B0Span5p53_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p53_0.signs i (model_adv320B0Span5p53_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p53_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p53_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p53_0 valid_adv320B0Span5p53_0
private def model_adv320B0Span5p53_1 : ChartReplay 64 14 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 156189373939888417905491099507482458060802133049592421599095060828930033738787123778937016498586530869297432454040963110533202717094917500673636473323205393317202811194233736340677180105226233612474517251444344096032136272935697560563083388123289245518765856069741016958465675500834595287215169923581197311133803112698823022432468307371231468286545593066519034201 j.val
  caps := ![cap_adv320B0Span5p53_0_0,cap_adv320B0Span5p53_0_2,cap_adv320B0Span5p53_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p53_1_0 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 3428368321058837456575752541530737693269032379417320318448190019772686437474351293395016180987473679667234657106003745682720145084347299761788401078685467075439757926668528640952062389041820884574465167965686124330214177548414649438413042913906816 (-994268168594393481/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p53_1_1 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 3158781200804652293363984198850020987391670235442609274825298037518981935661431224958270040610426724977953888339909444907478870959764991559775934571037098975280803983098121355872109635969740173171580343857789035268741309070022680200410387429073026 (-975409542694326628479/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p53_1_2 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 3364967954235349389608656577450366281067438559326932308401720648304891260930429619380625148261829525081489412996866833444915606316922032674219294274134549860367178367025580428676241079755928680291044030112068785549225876179968007220748021775298818 (-121114365080996751651/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p53_1 : ChartTree 14 3 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p53_1_0)
      (.leaf leaf_adv320B0Span5p53_1_1))
    (.leaf leaf_adv320B0Span5p53_1_2)

private theorem support_adv320B0Span5p53_1 : ∀ j, ((model_adv320B0Span5p53_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p53_1_0_valid : leaf_adv320B0Span5p53_1_0.Valid model_adv320B0Span5p53_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p53_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p53_1_1_valid : leaf_adv320B0Span5p53_1_1.Valid model_adv320B0Span5p53_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p53_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p53_1_2_valid : leaf_adv320B0Span5p53_1_2.Valid model_adv320B0Span5p53_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p53_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p53_1_2 (by decide +kernel)

private theorem valid_adv320B0Span5p53_1 : tree_adv320B0Span5p53_1.Valid model_adv320B0Span5p53_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p53_1_0_valid,leaf_adv320B0Span5p53_1_1_valid⟩,leaf_adv320B0Span5p53_1_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p53_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p53_1.orders model_adv320B0Span5p53_1.signs := by
    simpa only [model_adv320B0Span5p53_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p53_1.orders model_adv320B0Span5p53_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p53_1.orders model_adv320B0Span5p53_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p53_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p53_0_0_valid
    · exact cap_adv320B0Span5p53_0_2_valid
    · exact cap_adv320B0Span5p53_0_3_valid
  have hExtra : model_adv320B0Span5p53_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p53_1.extra.bound := by
    simp only [model_adv320B0Span5p53_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p53_1.signs i (model_adv320B0Span5p53_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p53_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p53_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p53_1 valid_adv320B0Span5p53_1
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
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p53_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p53_1 p ha hb X h

#print axioms solution
