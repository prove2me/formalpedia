-- Prove2me | solution 1 for Hlawka320.advB0Span5p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:57:55.390392+00:00
-- url     : https://prove2.me/submissions/3e0df6f0-9147-458d-a8c3-76db0137d73c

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
private def cap_adv320B0Span5p25_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p25_0_0_valid : cap_adv320B0Span5p25_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p25_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p25_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p25_0_1_valid : cap_adv320B0Span5p25_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p25_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p25_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p25_0_2_valid : cap_adv320B0Span5p25_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p25_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p25_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p25_0_3_valid : cap_adv320B0Span5p25_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p25_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p25_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p25_0_4_valid : cap_adv320B0Span5p25_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p25_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p25_0 : ChartReplay 64 14 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 102575221252390639274653251290603342879500610538072215911154727486994137300527780340599742730407349189831549947814021457204913675618056533630649934149422338713255449809152320146468180203113697589238379408432921998264386873428147284797367173292379728250734611228978316341652796928686733011077655288985344056588332955631056379444734515060216732869941354098216233133 j.val
  caps := ![cap_adv320B0Span5p25_0_0,cap_adv320B0Span5p25_0_1,cap_adv320B0Span5p25_0_2,cap_adv320B0Span5p25_0_3,cap_adv320B0Span5p25_0_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p25_0_0 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3094992135624203173438645739107889725606680174158873140438259247045352978801667416441004818629769896148165408200025967014059772471219225727011837490862906288143674496066682806015263881339821173999086096452759289296389664629574297170265330251645184 (-48949406792060799309/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_0_1 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 2963963594310535345521914208915000255821810494504628978729294834422267268090360453072720766454677227440440568647320600376904529313490262975711976045534322175007526348084164258567660960873137221658259191449896887325149281595666455864393499825893504 (-468019966806088986843/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_0_2 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 1182548371166022942197947846129884474066011369238577739450722234235882770057103817943512010549497302369171699551414515987820395181610913872488569423969337202273897651992547019175343267432318695110169034005941622711092715108241618066782850819973378 (-992980747942679211429/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_0_3 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3300896644506483663513397725682833939658903921214320707761563110956703222298052604806333860000664518901180916128293515503446307700619833345090558731656746047515742200619412149949046885986637841297008441276117200601312990983551715018848284194885762 (-1900932210415713158253/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_0_4 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3166574833377051171873458642374270516480788169388821296678980626361113685428905110761205284802673446709570290008614984408936966248917920671242700340694676632446397107974478418761517895983437639795687918204817660294375363917863739728809578436984962 (-6118302584555095983/1562500000000000000:ℚ) true)

private def tree_adv320B0Span5p25_0 : ChartTree 14 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p25_0_0)
          (.leaf leaf_adv320B0Span5p25_0_1))
        (.leaf leaf_adv320B0Span5p25_0_2))
      (.leaf leaf_adv320B0Span5p25_0_3))
    (.leaf leaf_adv320B0Span5p25_0_4)

private theorem support_adv320B0Span5p25_0 : ∀ j, ((model_adv320B0Span5p25_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p25_0_0_valid : leaf_adv320B0Span5p25_0_0.Valid model_adv320B0Span5p25_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p25_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_0_1_valid : leaf_adv320B0Span5p25_0_1.Valid model_adv320B0Span5p25_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p25_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_0_2_valid : leaf_adv320B0Span5p25_0_2.Valid model_adv320B0Span5p25_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p25_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_0_3_valid : leaf_adv320B0Span5p25_0_3.Valid model_adv320B0Span5p25_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p25_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_0_4_valid : leaf_adv320B0Span5p25_0_4.Valid model_adv320B0Span5p25_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p25_0_4 (by decide +kernel)

private theorem valid_adv320B0Span5p25_0 : tree_adv320B0Span5p25_0.Valid model_adv320B0Span5p25_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p25_0_0_valid,leaf_adv320B0Span5p25_0_1_valid⟩,leaf_adv320B0Span5p25_0_2_valid⟩,leaf_adv320B0Span5p25_0_3_valid⟩,leaf_adv320B0Span5p25_0_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p25_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p25_0.orders model_adv320B0Span5p25_0.signs := by
    simpa only [model_adv320B0Span5p25_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p25_0.orders model_adv320B0Span5p25_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p25_0.orders model_adv320B0Span5p25_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p25_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p25_0_0_valid
    · exact cap_adv320B0Span5p25_0_1_valid
    · exact cap_adv320B0Span5p25_0_2_valid
    · exact cap_adv320B0Span5p25_0_3_valid
    · exact cap_adv320B0Span5p25_0_4_valid
  have hExtra : model_adv320B0Span5p25_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p25_0.extra.bound := by
    simp only [model_adv320B0Span5p25_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p25_0.signs i (model_adv320B0Span5p25_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p25_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p25_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p25_0 valid_adv320B0Span5p25_0
private def model_adv320B0Span5p25_1 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 5351548284672908789010410305901878975757050825614749682755735430751203221864323138508002885258191163054108895378784576911108827636801631225399553729357832757421535385537613235989694304314056652696275035407540458035133532085182393849165433532766200812351662897167022245149177809768335668369987423338165686794770229251899448867876629029235699858952149007745217265401097943030655754323540646250330456110511601402442784646698837517721962782081317825053920071742729819706 j.val
  caps := ![cap_adv320B0Span5p25_0_0,cap_adv320B0Span5p25_0_1,cap_adv320B0Span5p25_0_4,cap_adv320B0Span5p25_0_2,cap_adv320B0Span5p25_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p25_1_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1887910056323685655369205601705041682135927066520215723012583555562992834403428237154141914482343436732161634229948044523424360898099279938197420315190762598975818714689840612512089882382448312375868337533537247998169309350692606352294867749384448 (-1958082618407358539853/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_1_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2727848708350564030721982137525073861780977878792219321381268617176094302335342014761399403878830408200947769586508866910156998140658913035626492612213301584505248014997912694468343205298819332047233940361840043966445074905662855536283574865465473 (-976534811893016433/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_1_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 717145864617407095104265675898726378093497413730176202364152367626464420666569184167619516410823154898983201472270021797054110634668856425499255403646379102930836909923595639813431312879549394430381747399572264452226843366364339280179513169371395 (-1952446495700664906807/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_1_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3371252714119926473247469026103113105563734918880491109008284716839403590881722340718985879105145966042311658959923680888542185510421389808560798636484109601008856340582884239022779297614090609139200009052823204423237348717506779003611534777319684 (-194144910056304951/50000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_1_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3376944802127919171961561094985823712834071892753214105409953208065372772715658466450351394094181232625257971484991912822178151021789868272932530436246846881905799357665922805192550426018833433998347677144758077330724787821223260602660693881319554 (-972363565916942249037/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p25_1 : ChartTree 18 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p25_1_0)
          (.leaf leaf_adv320B0Span5p25_1_1))
        (.leaf leaf_adv320B0Span5p25_1_2))
      (.leaf leaf_adv320B0Span5p25_1_3))
    (.leaf leaf_adv320B0Span5p25_1_4)

private theorem support_adv320B0Span5p25_1 : ∀ j, ((model_adv320B0Span5p25_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p25_1_0_valid : leaf_adv320B0Span5p25_1_0.Valid model_adv320B0Span5p25_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p25_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_1_1_valid : leaf_adv320B0Span5p25_1_1.Valid model_adv320B0Span5p25_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p25_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_1_2_valid : leaf_adv320B0Span5p25_1_2.Valid model_adv320B0Span5p25_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p25_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_1_3_valid : leaf_adv320B0Span5p25_1_3.Valid model_adv320B0Span5p25_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p25_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_1_4_valid : leaf_adv320B0Span5p25_1_4.Valid model_adv320B0Span5p25_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p25_1_4 (by decide +kernel)

private theorem valid_adv320B0Span5p25_1 : tree_adv320B0Span5p25_1.Valid model_adv320B0Span5p25_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p25_1_0_valid,leaf_adv320B0Span5p25_1_1_valid⟩,leaf_adv320B0Span5p25_1_2_valid⟩,leaf_adv320B0Span5p25_1_3_valid⟩,leaf_adv320B0Span5p25_1_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p25_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p25_1.orders model_adv320B0Span5p25_1.signs := by
    simpa only [model_adv320B0Span5p25_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p25_1.orders model_adv320B0Span5p25_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p25_1.orders model_adv320B0Span5p25_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p25_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p25_0_0_valid
    · exact cap_adv320B0Span5p25_0_1_valid
    · exact cap_adv320B0Span5p25_0_4_valid
    · exact cap_adv320B0Span5p25_0_2_valid
    · exact cap_adv320B0Span5p25_0_3_valid
  have hExtra : model_adv320B0Span5p25_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p25_1.extra.bound := by
    simp only [model_adv320B0Span5p25_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p25_1.signs i (model_adv320B0Span5p25_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p25_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p25_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p25_1 valid_adv320B0Span5p25_1
private def model_adv320B0Span5p25_2 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 103893798138731756107273507003503133990223670191618639235983494572447237486934056012161329308309477280379185313766991686680562141768353091503638670667250318840968859670065614036174060839881400604786433562507026615550588577128519340151428189434983651661963258217638378173339141232851832207927094806377122481970598825989999784128363710474219732555532734993004246156291313759372901697518918413547326917107029707387673429115548047174852494402108649916326158156793124228276089073771587752808780617981380108038531960029548584914155240492663594672111299056653967578578780349861 j.val
  caps := ![cap_adv320B0Span5p25_0_0,cap_adv320B0Span5p25_0_1,cap_adv320B0Span5p25_0_2,cap_adv320B0Span5p25_0_3,cap_adv320B0Span5p25_0_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p25_2_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 415956315084940524285805650464485625803181163061587737310157842736707726155737040095561534708700182483468839050907172521606950042184139212852720633688365401565344605009184849989465640885653751183096001557422552759557745083812440668593765182259330 (-245192994946980522033/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_2_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1729630277712367106241420138928180448926875610751784161855636911565616589444810701446680303985930679838116601567280647700398286014801713761548127489621121992601858997763005711382606712471624606649266033624908042282724977109624203807966842534137986 (-491363755797745369947/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_2_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1996468743438980144694818357845154593859042204581921894396005351808482682627964066249915668509522537735395621462323693888566034710061572272264394596789130566670328355854923480695345287483773075327169790303469187392552423523869161745623618341052546 (-494320510606296119217/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_2_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1653389529080319172549798091404852699765202441039062737292412995708407624009209858059518747503415314570986246215993771422792926054863525384078974549611326265843121008982724121137149522526235909451183630867797492768509663463703151651111381870870787 (-992796917046334371153/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_2_4 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1972068186499111740015812206866976706165940231103380750420901223550257856505130653118190140884698011717148447600397585950354169411946162055832606909084945486493846890695276006988455213388396599085107948308994804002483126424385559411337534977958018 (-977274297541035267/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p25_2 : ChartTree 22 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p25_2_0)
          (.leaf leaf_adv320B0Span5p25_2_1))
        (.leaf leaf_adv320B0Span5p25_2_2))
      (.leaf leaf_adv320B0Span5p25_2_3))
    (.leaf leaf_adv320B0Span5p25_2_4)

private theorem support_adv320B0Span5p25_2 : ∀ j, ((model_adv320B0Span5p25_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p25_2_0_valid : leaf_adv320B0Span5p25_2_0.Valid model_adv320B0Span5p25_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p25_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_2_1_valid : leaf_adv320B0Span5p25_2_1.Valid model_adv320B0Span5p25_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p25_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_2_2_valid : leaf_adv320B0Span5p25_2_2.Valid model_adv320B0Span5p25_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p25_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_2_3_valid : leaf_adv320B0Span5p25_2_3.Valid model_adv320B0Span5p25_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p25_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_2_4_valid : leaf_adv320B0Span5p25_2_4.Valid model_adv320B0Span5p25_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p25_2_4 (by decide +kernel)

private theorem valid_adv320B0Span5p25_2 : tree_adv320B0Span5p25_2.Valid model_adv320B0Span5p25_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p25_2_0_valid,leaf_adv320B0Span5p25_2_1_valid⟩,leaf_adv320B0Span5p25_2_2_valid⟩,leaf_adv320B0Span5p25_2_3_valid⟩,leaf_adv320B0Span5p25_2_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p25_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p25_2.orders model_adv320B0Span5p25_2.signs := by
    simpa only [model_adv320B0Span5p25_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p25_2.orders model_adv320B0Span5p25_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p25_2.orders model_adv320B0Span5p25_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p25_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p25_0_0_valid
    · exact cap_adv320B0Span5p25_0_1_valid
    · exact cap_adv320B0Span5p25_0_2_valid
    · exact cap_adv320B0Span5p25_0_3_valid
    · exact cap_adv320B0Span5p25_0_4_valid
  have hExtra : model_adv320B0Span5p25_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p25_2.extra.bound := by
    simp only [model_adv320B0Span5p25_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p25_2.signs i (model_adv320B0Span5p25_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p25_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p25_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p25_2 valid_adv320B0Span5p25_2
private def model_adv320B0Span5p25_3 : ChartReplay 64 15 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 11985758826786878922357231105885797162838183425644658001785900737469297806758117557632967039423340732909222754803440530119775940749164700970439972684494217367512681190076005252711807472554085097422479432969285416027882777697417449813158158473679350967715749786660765795324361920694601269749937845155450231897508010638807970546968331200734628006448983805529086121149473897439208450452741326 j.val
  caps := ![cap_adv320B0Span5p25_0_0,cap_adv320B0Span5p25_0_4,cap_adv320B0Span5p25_0_1,cap_adv320B0Span5p25_0_2,cap_adv320B0Span5p25_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p25_3_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 899607848742848312414249663550455023384630835185876470230419141790640078306577076466476612690325036251854744549740066765432057166078484963541249218841781578515167211563461964240482464900370218916094503624698608846124662181380968920104721050517760 (-1958355995531412987/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_3_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 2140702636163682352545662496574961826233846781840511027646496997153739543450711413651417412895681935500153910268212608597280163763824565610409866726046990004029833764969439666089393416905319502514733243842426965164007419443352998501633024130445442 (-58585176517131302811/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_3_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 938194606388668804981937100634581794385499779515277495936837973453676047712828908786805332392642376073419490871060145355374490055384986029204972441798553781112535863738189189960063460507682591566974428677552801717927952338386961798412431810679043 (-1978442576544130028763/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_3_3 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3303938457246720344480579855429574210168545283155755826089978869445921428280468621253491399340263786095680548039985021093650614742025461110714070445602002086708894786635484938058901737946539358075478613174641296305709078596064207570459461156348034 (-1902683980052358273843/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p25_3_4 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3054850845019855051941730931744455855193505170384111082260187397169291780273861610313009577478707613319733054186694834030127634810911195187410494522556571621745896689100456025928182778643191211611106636544360248256104519992670840273089809061802114 (-12047940832556158029/3125000000000000000:ℚ) true)

private def tree_adv320B0Span5p25_3 : ChartTree 15 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p25_3_0)
          (.leaf leaf_adv320B0Span5p25_3_1))
        (.leaf leaf_adv320B0Span5p25_3_2))
      (.leaf leaf_adv320B0Span5p25_3_3))
    (.leaf leaf_adv320B0Span5p25_3_4)

private theorem support_adv320B0Span5p25_3 : ∀ j, ((model_adv320B0Span5p25_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p25_3_0_valid : leaf_adv320B0Span5p25_3_0.Valid model_adv320B0Span5p25_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p25_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_3_1_valid : leaf_adv320B0Span5p25_3_1.Valid model_adv320B0Span5p25_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p25_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_3_2_valid : leaf_adv320B0Span5p25_3_2.Valid model_adv320B0Span5p25_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p25_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_3_3_valid : leaf_adv320B0Span5p25_3_3.Valid model_adv320B0Span5p25_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p25_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p25_3_4_valid : leaf_adv320B0Span5p25_3_4.Valid model_adv320B0Span5p25_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p25_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p25_3_4 (by decide +kernel)

private theorem valid_adv320B0Span5p25_3 : tree_adv320B0Span5p25_3.Valid model_adv320B0Span5p25_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p25_3_0_valid,leaf_adv320B0Span5p25_3_1_valid⟩,leaf_adv320B0Span5p25_3_2_valid⟩,leaf_adv320B0Span5p25_3_3_valid⟩,leaf_adv320B0Span5p25_3_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p25_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p25_3.orders model_adv320B0Span5p25_3.signs := by
    simpa only [model_adv320B0Span5p25_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p25_3.orders model_adv320B0Span5p25_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p25_3.orders model_adv320B0Span5p25_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p25_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p25_0_0_valid
    · exact cap_adv320B0Span5p25_0_4_valid
    · exact cap_adv320B0Span5p25_0_1_valid
    · exact cap_adv320B0Span5p25_0_2_valid
    · exact cap_adv320B0Span5p25_0_3_valid
  have hExtra : model_adv320B0Span5p25_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p25_3.extra.bound := by
    simp only [model_adv320B0Span5p25_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p25_3.signs i (model_adv320B0Span5p25_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p25_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p25_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p25_3 valid_adv320B0Span5p25_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p25_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p25_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p25_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p25_3 p ha hb X h

#print axioms solution
