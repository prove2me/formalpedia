-- Prove2me | solution 1 for Hlawka320.advB0Span5p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:24:30.991018+00:00
-- url     : https://prove2.me/submissions/c0cb86a6-2028-4b6b-9ab5-044ddd545184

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

private def model_adv320B0Span5p36_0 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 217050014631095265176474307408081558385759056347110897406130777434661555737072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_0_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3305607700891038743535683297003895798190199500897033424555869077207248767961214813348937916618470946351104688070991472847548021205348842952214357287183710427432459272244290877925768886030998590002480006835878489210892365577353105129515245926088738 (-1929262329841481846847/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_0 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p36_0_0

private theorem support_adv320B0Span5p36_0 : ∀ j, ((model_adv320B0Span5p36_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_0_0_valid : leaf_adv320B0Span5p36_0_0.Valid model_adv320B0Span5p36_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_0_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_0 : tree_adv320B0Span5p36_0.Valid model_adv320B0Span5p36_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_0_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_0.orders model_adv320B0Span5p36_0.signs := by
    simpa only [model_adv320B0Span5p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_0.orders model_adv320B0Span5p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_0.orders model_adv320B0Span5p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_0.extra.bound := by
    simp only [model_adv320B0Span5p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_0.signs i (model_adv320B0Span5p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_0 valid_adv320B0Span5p36_0

private def model_adv320B0Span5p36_1 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 155676037145685574322334175160518248197147844974602594933810766771843665694360479635189048820679941619687185697115888398984253130160018261035708353128081655 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3403462453650227242020347497266913659641620060096859453919323329299663044529950227163134962824863116231601820163302012377942528231365946193261832509303397370153818741689787341834439675863327245990432170680522803843371356176364410410762468692881442 (-123045401348190488061/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_1 : ChartTree 6 0 :=
  .leaf leaf_adv320B0Span5p36_1_0

private theorem support_adv320B0Span5p36_1 : ∀ j, ((model_adv320B0Span5p36_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_1_0_valid : leaf_adv320B0Span5p36_1_0.Valid model_adv320B0Span5p36_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_1_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_1 : tree_adv320B0Span5p36_1.Valid model_adv320B0Span5p36_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_1_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_1.orders model_adv320B0Span5p36_1.signs := by
    simpa only [model_adv320B0Span5p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_1.orders model_adv320B0Span5p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_1.orders model_adv320B0Span5p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_1.extra.bound := by
    simp only [model_adv320B0Span5p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_1.signs i (model_adv320B0Span5p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_1 valid_adv320B0Span5p36_1
private def cap_adv320B0Span5p36_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_0_valid : cap_adv320B0Span5p36_2_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_1_valid : cap_adv320B0Span5p36_2_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_2_valid : cap_adv320B0Span5p36_2_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_3_valid : cap_adv320B0Span5p36_2_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_4_valid : cap_adv320B0Span5p36_2_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(9956093/25000000:ℚ),(14659007/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_5_valid : cap_adv320B0Span5p36_2_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_6_valid : cap_adv320B0Span5p36_2_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_7_valid : cap_adv320B0Span5p36_2_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(35522297/100000000:ℚ),(50330731/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_8_valid : cap_adv320B0Span5p36_2_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_2_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_2_9_valid : cap_adv320B0Span5p36_2_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_2_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p36_2 : ChartReplay 64 37 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2719749701485555999759362664237206334787977446525646858688656486538113816545706237084219129054644416195611350888555184316934870667095840707027766048423702596905386847624546161320388892563551897480320713225284103407754112493449710494404729555128255849783690130678807728667711024432658221649853188485329458844879757265080812617870915152966157070427125867865506527118928735617813169430605545440271417886932643932936299733287405948425347625921069802379649434280329600905745248610761002334929945932677708312449356790090353481494004116946999736142982395036856355711559524645585745918641820746386842908303950484439201547639545742542991894117564544510502831948334778493334212457235425724175333770633707931713177608953061714980637970385143176197344468420678258867437783880594075920508301158732060459820753308090684083145891763285366357130280599982430667919245519560871238005563956240246083734814934101605871161418205068368712892005412012233622929833764944789221059496 j.val
  caps := ![cap_adv320B0Span5p36_2_0,cap_adv320B0Span5p36_2_1,cap_adv320B0Span5p36_2_2,cap_adv320B0Span5p36_2_3,cap_adv320B0Span5p36_2_4,cap_adv320B0Span5p36_2_5,cap_adv320B0Span5p36_2_6,cap_adv320B0Span5p36_2_7,cap_adv320B0Span5p36_2_8,cap_adv320B0Span5p36_2_9]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_2_0 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3363804203388291666877794639683470042817579750126032392507064298479700220622408650862006308128703516614188274503646454743420194338585965917931073356112925027486292777261986376838226045547333883734089259009183435332892827408742666106141104366370945 (-193715964889128693/50000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_1 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3276829279912807714378595134372644578348532773965253610793225258589675324810164775002035394953785086910211699886578441053196718855070759981260671257662079838727295932352779728286216919756726815845827397090234688855735327243890666969476324414840962 (-985681821099280413/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_2 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3285725426996593435202810551820141981574630225188757160035863359666086426255477504177357375555387607820838470203090167857673376966927923509621663199599424593408905627246737001905704975746472521609390490325262044706766644486401952904720411909120129 (-1892195378923809649527/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_3 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3259546958614695015315580678874232020502997129443536522902294876379434740686093276644400838456768085775099808915411773059423450906211174957668723012685681656903432811468707994483727110895272740639276819956360418650855231569284670051631349815443586 (-9385597968079992741/2500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_4 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3390911323014625596071047756350543201294940227642962829827734488389732182954986244204695780587094175170712776718034272176487585144496145341418385324593890956883790607717056742039465454835469034681285376791418271651993227092755290625076283685904513 (-1952770170343628928027/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_5 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 3384648807209445951771210240761055683708063793075582952686926871119134640113476202290473120969805827153543294287646931532224348631101436332649900529508875258020439540758626062372926807183249541349066621984334892401275404880713077634016938103996546 (-1957248057398140771761/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_6 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 2074530771653803653215177469947147744972838274665612256540087283927775011057376642088071161323673571705425124440687836000633846551708647833806441629066985044452850159180344561167030549176626613669037031422373664854685825300603241307410238421958785 (-9704133581828733/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_7 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 1895766644329226695550746604818628356635973499664811231008092965043478432594583711908104100066660168198458513093507511856114423610887753316845605905507040882733477284767486455258397131838751897653640244735839084778103892386340665397330192127271042 (-3971680720172599863/1000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_2_8 : ReplayLeaf 37 10 := (decodeReplayLeaf 16 2024816087702897682737247459022816698552058529437407261094317090615923115588920332201785069336760702807002640724781655742788365475150978333450702510223378154328145344565964000369664361917452484211382112390592255394907180637524383584068192934232193 (-949367189226765551823/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_2 : ChartTree 37 10 :=
  .split 2 false
    (.leaf leaf_adv320B0Span5p36_2_0)
    (.split 2 true
      (.leaf leaf_adv320B0Span5p36_2_1)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p36_2_2)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p36_2_3)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p36_2_4)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p36_2_5)
              (.split 0 true
                (.split 0 false
                  (.leaf leaf_adv320B0Span5p36_2_6)
                  (.leaf leaf_adv320B0Span5p36_2_7))
                (.leaf leaf_adv320B0Span5p36_2_8)))))))

private theorem support_adv320B0Span5p36_2 : ∀ j, ((model_adv320B0Span5p36_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_2_0_valid : leaf_adv320B0Span5p36_2_0.Valid model_adv320B0Span5p36_2 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B0Span5p36_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_1_valid : leaf_adv320B0Span5p36_2_1.Valid model_adv320B0Span5p36_2 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p36_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_2_valid : leaf_adv320B0Span5p36_2_2.Valid model_adv320B0Span5p36_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span5p36_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_3_valid : leaf_adv320B0Span5p36_2_3.Valid model_adv320B0Span5p36_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p36_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_4_valid : leaf_adv320B0Span5p36_2_4.Valid model_adv320B0Span5p36_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv320B0Span5p36_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_5_valid : leaf_adv320B0Span5p36_2_5.Valid model_adv320B0Span5p36_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span5p36_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_6_valid : leaf_adv320B0Span5p36_2_6.Valid model_adv320B0Span5p36_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p36_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_7_valid : leaf_adv320B0Span5p36_2_7.Valid model_adv320B0Span5p36_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p36_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_2_8_valid : leaf_adv320B0Span5p36_2_8.Valid model_adv320B0Span5p36_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p36_2_8 (by decide +kernel)

private theorem valid_adv320B0Span5p36_2 : tree_adv320B0Span5p36_2.Valid model_adv320B0Span5p36_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p36_2_0_valid,⟨leaf_adv320B0Span5p36_2_1_valid,⟨leaf_adv320B0Span5p36_2_2_valid,⟨leaf_adv320B0Span5p36_2_3_valid,⟨leaf_adv320B0Span5p36_2_4_valid,⟨leaf_adv320B0Span5p36_2_5_valid,⟨⟨leaf_adv320B0Span5p36_2_6_valid,leaf_adv320B0Span5p36_2_7_valid⟩,leaf_adv320B0Span5p36_2_8_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p36_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_2.orders model_adv320B0Span5p36_2.signs := by
    simpa only [model_adv320B0Span5p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_2.orders model_adv320B0Span5p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_2.orders model_adv320B0Span5p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p36_2_0_valid
    · exact cap_adv320B0Span5p36_2_1_valid
    · exact cap_adv320B0Span5p36_2_2_valid
    · exact cap_adv320B0Span5p36_2_3_valid
    · exact cap_adv320B0Span5p36_2_4_valid
    · exact cap_adv320B0Span5p36_2_5_valid
    · exact cap_adv320B0Span5p36_2_6_valid
    · exact cap_adv320B0Span5p36_2_7_valid
    · exact cap_adv320B0Span5p36_2_8_valid
    · exact cap_adv320B0Span5p36_2_9_valid
  have hExtra : model_adv320B0Span5p36_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_2.extra.bound := by
    simp only [model_adv320B0Span5p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_2.signs i (model_adv320B0Span5p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_2 valid_adv320B0Span5p36_2

private def model_adv320B0Span5p36_3 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1608005346393373420436449686695914750555679744867886089867141111563822324633546962812201582667774722735180472805664726635571224220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_3_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3343518905324628003211837898909136854241207821146455307781923678964449106465120220470454756447155628045302106671358206561160264674099139555480120355691768321019372589391813071640983080105492462968507110302683858338917169497235696419462844916408354 (-962738826806514457047/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_3 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p36_3_0

private theorem support_adv320B0Span5p36_3 : ∀ j, ((model_adv320B0Span5p36_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_3_0_valid : leaf_adv320B0Span5p36_3_0.Valid model_adv320B0Span5p36_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_3_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_3 : tree_adv320B0Span5p36_3.Valid model_adv320B0Span5p36_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_3_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_3.orders model_adv320B0Span5p36_3.signs := by
    simpa only [model_adv320B0Span5p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_3.orders model_adv320B0Span5p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_3.orders model_adv320B0Span5p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_3.extra.bound := by
    simp only [model_adv320B0Span5p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_3.signs i (model_adv320B0Span5p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_3 valid_adv320B0Span5p36_3

private def model_adv320B0Span5p36_4 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1589557288524520795963956785433374907617462394402831298843762421521878253295916288721191337295739818119417427110042480405631377052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_4_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3320352425946538308955337920884238779861704243647345283668111802723338866165788498763184156635753174365622517712387880481725706805185634130575967229859338499191194048600811544915474097817214999285941266889554398749396650251721320883492099812855842 (-1912136473568310336441/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_4 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p36_4_0

private theorem support_adv320B0Span5p36_4 : ∀ j, ((model_adv320B0Span5p36_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_4_0_valid : leaf_adv320B0Span5p36_4_0.Valid model_adv320B0Span5p36_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_4 : tree_adv320B0Span5p36_4.Valid model_adv320B0Span5p36_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_4.orders model_adv320B0Span5p36_4.signs := by
    simpa only [model_adv320B0Span5p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_4.orders model_adv320B0Span5p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_4.orders model_adv320B0Span5p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_4.extra.bound := by
    simp only [model_adv320B0Span5p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_4.signs i (model_adv320B0Span5p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_4 valid_adv320B0Span5p36_4

private def model_adv320B0Span5p36_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2115409659260926108232651575566081428587982965698791739399807989696220601641664611967128560824032116626127066621790583931144556209429219834310663209537745725342067758172253665099589649219341328289948134683526716070024616743056485054509240946851840 (-905877980300124537/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_5 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p36_5_0

private theorem support_adv320B0Span5p36_5 : ∀ j, ((model_adv320B0Span5p36_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_5_0_valid : leaf_adv320B0Span5p36_5_0.Valid model_adv320B0Span5p36_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_5 : tree_adv320B0Span5p36_5.Valid model_adv320B0Span5p36_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_5.orders model_adv320B0Span5p36_5.signs := by
    simpa only [model_adv320B0Span5p36_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_5.orders model_adv320B0Span5p36_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_5.orders model_adv320B0Span5p36_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_5.extra.bound := by
    simp only [model_adv320B0Span5p36_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_5.signs i (model_adv320B0Span5p36_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_5 valid_adv320B0Span5p36_5

private def model_adv320B0Span5p36_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 307935401152390591978598208239223709989423640746531185700498002518959610669654987063642090851572393354940265580115921154094195822666818037769227191226044174931188162218418338497051442991470389262637312525967852293374585337542352896 (-1715244468905014908657/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_6 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p36_6_0

private theorem support_adv320B0Span5p36_6 : ∀ j, ((model_adv320B0Span5p36_6.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_6_0_valid : leaf_adv320B0Span5p36_6_0.Valid model_adv320B0Span5p36_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_6_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_6 : tree_adv320B0Span5p36_6.Valid model_adv320B0Span5p36_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_6_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_6 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_6.orders model_adv320B0Span5p36_6.signs := by
    simpa only [model_adv320B0Span5p36_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_6.orders model_adv320B0Span5p36_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_6.orders model_adv320B0Span5p36_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_6.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_6.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_6.extra.bound := by
    simp only [model_adv320B0Span5p36_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_6.signs i (model_adv320B0Span5p36_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_6 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_6 valid_adv320B0Span5p36_6

private def model_adv320B0Span5p36_7 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2409734391693828284929989161318920209441351289493980 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 12225237492821626575561531956676592768158228374650429107476395434450256668784813478103626203486623366516372250603716742293696827639340849951338019736439975364659276830988557310395813888 (-1987052106273601076367/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_7 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_7_0

private theorem support_adv320B0Span5p36_7 : ∀ j, ((model_adv320B0Span5p36_7.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_7_0_valid : leaf_adv320B0Span5p36_7_0.Valid model_adv320B0Span5p36_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_7_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_7 : tree_adv320B0Span5p36_7.Valid model_adv320B0Span5p36_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_7_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_7 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_7.orders model_adv320B0Span5p36_7.signs := by
    simpa only [model_adv320B0Span5p36_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_7.orders model_adv320B0Span5p36_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_7.orders model_adv320B0Span5p36_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_7.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_7.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_7.extra.bound := by
    simp only [model_adv320B0Span5p36_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_7.signs i (model_adv320B0Span5p36_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_7 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_7 valid_adv320B0Span5p36_7

private def model_adv320B0Span5p36_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 488032775086260944643209230837443518234671342248846037050300513607336976167466921663449007326391902173785238990904949697572756169858568128192706351127755052626356286438292663456549666329239013884541475629198652359194964467740356608 (-993525073873869375429/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_8 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p36_8_0

private theorem support_adv320B0Span5p36_8 : ∀ j, ((model_adv320B0Span5p36_8.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_8_0_valid : leaf_adv320B0Span5p36_8_0.Valid model_adv320B0Span5p36_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_8_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_8 : tree_adv320B0Span5p36_8.Valid model_adv320B0Span5p36_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_8_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_8 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_8.orders model_adv320B0Span5p36_8.signs := by
    simpa only [model_adv320B0Span5p36_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_8.orders model_adv320B0Span5p36_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_8.orders model_adv320B0Span5p36_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_8.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_8.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_8.extra.bound := by
    simp only [model_adv320B0Span5p36_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_8.signs i (model_adv320B0Span5p36_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_8 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_8 valid_adv320B0Span5p36_8
private def cap_adv320B0Span5p36_9_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_9_1_valid : cap_adv320B0Span5p36_9_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_9_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p36_9 : ChartReplay 64 14 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 127400771402207908568120059360586794399706003942264141266203891310114236530591035263143341023494815164273500387807047068802744504487041019596955944010342654892782891026779132906636441229628260270831836556856034961233363977186063299645607380627188013000687663429039294181038702166538079108380149978465338283723407736731701989219482420097211480934342097061473376900 j.val
  caps := ![cap_adv320B0Span5p36_2_1,cap_adv320B0Span5p36_9_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_9_0 : ReplayLeaf 14 2 := (decodeReplayLeaf 16 282825968737551981603956156320100015196677436827927572711413258929820339839275783884608382260511151649505243977567807399372740485269342810218593354181365565951751217356374402072115112929622107806310947155179082720030397026416657700244534273962115 (-971222011709653582137/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_9_1 : ReplayLeaf 14 2 := (decodeReplayLeaf 16 946832107443866481896438508210283871877688702100233053698631392900501497580690944840047005700133091122538130519825040029952904442004836573167877127223379435620086381438407528858432504177327723192626247958022080761819566744982556261774377564950659 (-1963140259278815206839/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_9_2 : ReplayLeaf 14 2 := (decodeReplayLeaf 16 1041791379123302450654437658638943936710552941989965706929116618667607860130182714573427513700801869404545231504010144778963179155194357181155689830318242382651982875997047430802939381338392065211049641085042605562914088363696096455893492283453571 (-992830500698114421/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_9 : ChartTree 14 2 :=
  .split 2 false
    (.leaf leaf_adv320B0Span5p36_9_0)
    (.split 1 false
      (.leaf leaf_adv320B0Span5p36_9_1)
      (.leaf leaf_adv320B0Span5p36_9_2))

private theorem support_adv320B0Span5p36_9 : ∀ j, ((model_adv320B0Span5p36_9.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_9_0_valid : leaf_adv320B0Span5p36_9_0.Valid model_adv320B0Span5p36_9 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_9) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B0Span5p36_9_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_9_1_valid : leaf_adv320B0Span5p36_9_1.Valid model_adv320B0Span5p36_9 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_9) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p36_9_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_9_2_valid : leaf_adv320B0Span5p36_9_2.Valid model_adv320B0Span5p36_9 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_9) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span5p36_9_2 (by decide +kernel)

private theorem valid_adv320B0Span5p36_9 : tree_adv320B0Span5p36_9.Valid model_adv320B0Span5p36_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p36_9_0_valid,⟨leaf_adv320B0Span5p36_9_1_valid,leaf_adv320B0Span5p36_9_2_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p36_9 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_9.orders model_adv320B0Span5p36_9.signs := by
    simpa only [model_adv320B0Span5p36_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_9.orders model_adv320B0Span5p36_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_9.orders model_adv320B0Span5p36_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_9.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p36_2_1_valid
    · exact cap_adv320B0Span5p36_9_1_valid
  have hExtra : model_adv320B0Span5p36_9.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_9.extra.bound := by
    simp only [model_adv320B0Span5p36_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_9.signs i (model_adv320B0Span5p36_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_9 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_9 valid_adv320B0Span5p36_9

private def model_adv320B0Span5p36_10 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3562007014114281515204442642929324392666623522273579316871791697782503202785189798849297459055421044705917019725568057729384361100862553518741501278140453174380618677278797149589573632 (-862821872758108521/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_10 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p36_10_0

private theorem support_adv320B0Span5p36_10 : ∀ j, ((model_adv320B0Span5p36_10.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_10_0_valid : leaf_adv320B0Span5p36_10_0.Valid model_adv320B0Span5p36_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_10_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_10 : tree_adv320B0Span5p36_10.Valid model_adv320B0Span5p36_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_10_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_10 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_10.orders model_adv320B0Span5p36_10.signs := by
    simpa only [model_adv320B0Span5p36_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_10.orders model_adv320B0Span5p36_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_10.orders model_adv320B0Span5p36_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_10.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_10.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_10.extra.bound := by
    simp only [model_adv320B0Span5p36_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_10.signs i (model_adv320B0Span5p36_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_10 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_10 valid_adv320B0Span5p36_10

private def model_adv320B0Span5p36_11 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_11_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29626234677582578991477528612297943741717655444268562906497231461834348133052662769997901977938941771314700255463440180879523027279724903506230868136578555404236531400710947843337725961004547595055104 (-472502607844515879/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_11 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p36_11_0

private theorem support_adv320B0Span5p36_11 : ∀ j, ((model_adv320B0Span5p36_11.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_11_0_valid : leaf_adv320B0Span5p36_11_0.Valid model_adv320B0Span5p36_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_11_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_11 : tree_adv320B0Span5p36_11.Valid model_adv320B0Span5p36_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_11_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_11 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_11.orders model_adv320B0Span5p36_11.signs := by
    simpa only [model_adv320B0Span5p36_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_11.orders model_adv320B0Span5p36_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_11.orders model_adv320B0Span5p36_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_11.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_11.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_11.extra.bound := by
    simp only [model_adv320B0Span5p36_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_11.signs i (model_adv320B0Span5p36_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_11 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_11 valid_adv320B0Span5p36_11

private def model_adv320B0Span5p36_12 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 721809711944088817841344713504011501070969934884446472849522748104793807052318591064240335610348946226157261338978773803385566221330055771290543916735321396014284384095234593479097612250422064578936221757909405902558555415873511458 (-936024462012403067163/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_12 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_12_0

private theorem support_adv320B0Span5p36_12 : ∀ j, ((model_adv320B0Span5p36_12.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_12_0_valid : leaf_adv320B0Span5p36_12_0.Valid model_adv320B0Span5p36_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_12_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_12 : tree_adv320B0Span5p36_12.Valid model_adv320B0Span5p36_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_12_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_12 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_12.orders model_adv320B0Span5p36_12.signs := by
    simpa only [model_adv320B0Span5p36_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_12.orders model_adv320B0Span5p36_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_12.orders model_adv320B0Span5p36_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_12.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_12.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_12.extra.bound := by
    simp only [model_adv320B0Span5p36_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_12.signs i (model_adv320B0Span5p36_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_12 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_12 valid_adv320B0Span5p36_12

private def model_adv320B0Span5p36_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 702183593907077047907114096375757540647999154455099591703760411494436713975740154080626889020222321712367476091405044671366146057820524076242288039484007279147943535632939081850154761267926063676577256813313028255261822370519175202 (-364229534036402537907/100000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_13 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_13_0

private theorem support_adv320B0Span5p36_13 : ∀ j, ((model_adv320B0Span5p36_13.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_13_0_valid : leaf_adv320B0Span5p36_13_0.Valid model_adv320B0Span5p36_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_13_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_13 : tree_adv320B0Span5p36_13.Valid model_adv320B0Span5p36_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_13_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_13 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_13.orders model_adv320B0Span5p36_13.signs := by
    simpa only [model_adv320B0Span5p36_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_13.orders model_adv320B0Span5p36_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_13.orders model_adv320B0Span5p36_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_13.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_13.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_13.extra.bound := by
    simp only [model_adv320B0Span5p36_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_13.signs i (model_adv320B0Span5p36_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_13 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_13 valid_adv320B0Span5p36_13

private def model_adv320B0Span5p36_14 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 15085630680916670642333499286138432153230970637693810648457279782429206340871159424151717445759579588280 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_14_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2313522515137591121258400476700292823447466458563233246718356452747483553427693023091114139921437173617173819538113007674761945868027489317772246570505019072869616948985274121226185351423121668844833049036923607472952558518391157051242998778077184 (-1987319114808124131963/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_14 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p36_14_0

private theorem support_adv320B0Span5p36_14 : ∀ j, ((model_adv320B0Span5p36_14.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_14_0_valid : leaf_adv320B0Span5p36_14_0.Valid model_adv320B0Span5p36_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_14_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_14 : tree_adv320B0Span5p36_14.Valid model_adv320B0Span5p36_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_14_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_14 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_14.orders model_adv320B0Span5p36_14.signs := by
    simpa only [model_adv320B0Span5p36_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_14.orders model_adv320B0Span5p36_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_14.orders model_adv320B0Span5p36_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_14.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_14.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_14.extra.bound := by
    simp only [model_adv320B0Span5p36_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_14.signs i (model_adv320B0Span5p36_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_14 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_14 valid_adv320B0Span5p36_14

private def model_adv320B0Span5p36_15 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 133903578579664171158421999297271771507124909648254431863736220597228772830336127682742221270251399437763878576583760500731360180726418889730539655376816343148531263621956452093856683050480210392907101427834187104256 (-990582112398011979/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_15 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_15_0

private theorem support_adv320B0Span5p36_15 : ∀ j, ((model_adv320B0Span5p36_15.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_15_0_valid : leaf_adv320B0Span5p36_15_0.Valid model_adv320B0Span5p36_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_15_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_15 : tree_adv320B0Span5p36_15.Valid model_adv320B0Span5p36_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_15_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_15 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_15.orders model_adv320B0Span5p36_15.signs := by
    simpa only [model_adv320B0Span5p36_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_15.orders model_adv320B0Span5p36_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_15.orders model_adv320B0Span5p36_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_15.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_15.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_15.extra.bound := by
    simp only [model_adv320B0Span5p36_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_15.signs i (model_adv320B0Span5p36_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_15 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_15 valid_adv320B0Span5p36_15

private def model_adv320B0Span5p36_16 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 172543659820760938057467350608686188810135356900613398590123042947038869510592 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2812968048434647860507246164853023294571118088695701492934996703792401146850463687481422345282570615500899163492585257439722265676322059848671005795410830443792528849791597392861454307805671422539291401078085791622549023512816570541338141933961250 (-1929189693065106945237/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_16 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p36_16_0

private theorem support_adv320B0Span5p36_16 : ∀ j, ((model_adv320B0Span5p36_16.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_16_0_valid : leaf_adv320B0Span5p36_16_0.Valid model_adv320B0Span5p36_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_16_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_16 : tree_adv320B0Span5p36_16.Valid model_adv320B0Span5p36_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_16_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_16 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_16.orders model_adv320B0Span5p36_16.signs := by
    simpa only [model_adv320B0Span5p36_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_16.orders model_adv320B0Span5p36_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_16.orders model_adv320B0Span5p36_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_16.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_16.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_16.extra.bound := by
    simp only [model_adv320B0Span5p36_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_16.signs i (model_adv320B0Span5p36_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_16 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_16 valid_adv320B0Span5p36_16

private def model_adv320B0Span5p36_17 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 783375334956939391809191666410417156582244902781170544876315675624540569361813905900959388500952116384551190104760726631157163621 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_17_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2440127922846161396485158790894343091604856412037810054604827696439351704107078965265624394198479592063525519276145763140557769356148912561848435681207488833598782378828138497969768959458311071523747487767236453519275765236013301652007755041181696 (-61977448223890209813/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_17 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p36_17_0

private theorem support_adv320B0Span5p36_17 : ∀ j, ((model_adv320B0Span5p36_17.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_17_0_valid : leaf_adv320B0Span5p36_17_0.Valid model_adv320B0Span5p36_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_17_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_17 : tree_adv320B0Span5p36_17.Valid model_adv320B0Span5p36_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_17_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_17 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_17.orders model_adv320B0Span5p36_17.signs := by
    simpa only [model_adv320B0Span5p36_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_17.orders model_adv320B0Span5p36_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_17.orders model_adv320B0Span5p36_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_17.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_17.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_17.extra.bound := by
    simp only [model_adv320B0Span5p36_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_17.signs i (model_adv320B0Span5p36_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_17 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_17 valid_adv320B0Span5p36_17

private def model_adv320B0Span5p36_18 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 699668569187147655819452983501894255363307560141574186046801045092325295640294940045362884184596876825620609410772813293546958399191889847125167119631834108272363058601646484308606083516255203442063849562418051142060418106602450978 (-90731240087628941361/25000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_18 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_18_0

private theorem support_adv320B0Span5p36_18 : ∀ j, ((model_adv320B0Span5p36_18.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_18_0_valid : leaf_adv320B0Span5p36_18_0.Valid model_adv320B0Span5p36_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_18_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_18 : tree_adv320B0Span5p36_18.Valid model_adv320B0Span5p36_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_18_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_18 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_18.orders model_adv320B0Span5p36_18.signs := by
    simpa only [model_adv320B0Span5p36_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_18.orders model_adv320B0Span5p36_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_18.orders model_adv320B0Span5p36_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_18.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_18.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_18.extra.bound := by
    simp only [model_adv320B0Span5p36_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_18.signs i (model_adv320B0Span5p36_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_18 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_18 valid_adv320B0Span5p36_18

private def model_adv320B0Span5p36_19 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 728680790756539565479600973989180692399493184874467410350221518611526504463707073939498901913080776873087498277322133641558368518472098378028880504062674637412902828860752521370654710279620105199738357740285463546127311586147995682 (-1889869427776781667111/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_19 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_19_0

private theorem support_adv320B0Span5p36_19 : ∀ j, ((model_adv320B0Span5p36_19.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_19_0_valid : leaf_adv320B0Span5p36_19_0.Valid model_adv320B0Span5p36_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_19_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_19 : tree_adv320B0Span5p36_19.Valid model_adv320B0Span5p36_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_19_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_19 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_19.orders model_adv320B0Span5p36_19.signs := by
    simpa only [model_adv320B0Span5p36_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_19.orders model_adv320B0Span5p36_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_19.orders model_adv320B0Span5p36_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_19.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_19.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_19.extra.bound := by
    simp only [model_adv320B0Span5p36_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_19.signs i (model_adv320B0Span5p36_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_19 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_19 valid_adv320B0Span5p36_19
private def cap_adv320B0Span5p36_20_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_20_4_valid : cap_adv320B0Span5p36_20_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_20_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p36_20_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p36_20_5_valid : cap_adv320B0Span5p36_20_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p36_20_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p36_20 : ChartReplay 64 35 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 482960879423343431848032786376710972893533702747129781095139620761541253783841311372410078683899051140779185175608508886299772541426651285462870062661174520214231544637026011605951661868165713227945069708031712972816660362486939788001126723447419780222159956881032865003550173562749245774050402390441574706720053692359579370979947181215946358470397387544280458683121959773552229127177485825360172945187380232547821100307829579331248154476651162194293618680480140673836032528604310888416897112131234172016954285664917947386233338305090185432846104744947100073927454059872485058646380305249411017103823559113687461417697538897169058898947832025302160282711164318658583991674811729076287169020336479319023620972555453794570745281896686788977686625946036099797687642938920639784909662907024554117038164676085634200342819988619627453482166312391246187305362644127655924636033561205479287618669540530943354532133 j.val
  caps := ![cap_adv320B0Span5p36_2_1,cap_adv320B0Span5p36_2_2,cap_adv320B0Span5p36_2_3,cap_adv320B0Span5p36_2_7,cap_adv320B0Span5p36_20_4,cap_adv320B0Span5p36_20_5,cap_adv320B0Span5p36_2_9,cap_adv320B0Span5p36_2_0]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_20_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2221495033960249525737084783966269356033245600647919340968377301662894595051635133525058994861863321325165855750331591483820640945430578941427539803335852040693778527929618731482092819034557991589812315353823178981804685753540417148313583036272769 (-1987052204116805188173/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3371008003199626002371324204991954214409599706657101246081528948069343058081185794770661463484128372956291511449502964273428268123140330862013596424207184273811730795022174045790432867831476296988463160551173143464246118271149793394683251694833795 (-1941308218931620753401/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2490888260857253965008734264815802858310870229390771587010901159606096107324898973537709309151867463322123802288253668052803149162329621117128024187623178666372119818786441155713870888736203662082714971670063253895280603117302691708909390580547842 (-982023616888702041897/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2682849873419587517004138971407853844424188031595701273386631944570915064314447815390294490666238135762877575573209448006787915017083806566117317583881672637665602154899616208933363993157152484825006196369805414551692429996264460908564538988101890 (-487387209663578212041/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3241032695603176762388261001555857746401784073884782757422781308245790260473108887199373824877134407066904432551804388592048914818992857169478610975291002715363167177244506032456586291778402779214825327165904038120061514045876474765001122101485697 (-233307192166837239999/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2282532918060782431230873648473452223632893522353132420048178844929755164199726656700538976311852074838580832978852596796407235204748804854959819568059030148626681855678988843424537414991058936252539086562861589067927847067678642428731384270582273 (-1985025781701287241987/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_6 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2974173652800774753423088766276224707364410215553658879957235936708410801750323387513767699837181112628233372537096908965942996080715520327303778839935218644346857841759477265311505924287611267130183475144914425558374391358201312696202850664255617 (-491740136066329042101/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_7 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2592280134803771060987939550139144647260389559172028716274763160653484736161395978201807290257659718341699448440516262319467130809905661716275440278941719187261776131121128570529138230273375138211531683369753550102085238717679257079811410698358915 (-97963594223120775033/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_8 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 1499245638514857605276074327596265529790053299936429370117876023461382776219008990152348307814333183360958268324933073002142969439072912043417606733397102775425714746509960589328195882601842870467461053304644204098294454620969817057737383806382338 (-495167358508723059561/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_9 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3278394596300926486936510632241351572268373844652565729438765083273791280641013138075316565509025440641807715725131676153084732236494998509721894607994437500439280795566407151517729941323850547698833706179142781194003886479816862191670000353697921 (-235996709936972373/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_20_10 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3040954755035596368306050414210783444051257714168198353028602550897161769771106405138897341105330794664930785983146455891154448586492606419699445404313114003480786491794450950211678071977717982268696550085389012219521145346415966082993552500240513 (-437808985383160017/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_20 : ChartTree 35 8 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B0Span5p36_20_0)
      (.split 0 true
        (.leaf leaf_adv320B0Span5p36_20_1)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv320B0Span5p36_20_2)
            (.leaf leaf_adv320B0Span5p36_20_3))
          (.leaf leaf_adv320B0Span5p36_20_4))))
    (.split 1 true
      (.leaf leaf_adv320B0Span5p36_20_5)
      (.split 0 false
        (.leaf leaf_adv320B0Span5p36_20_6)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p36_20_7)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv320B0Span5p36_20_8)
              (.leaf leaf_adv320B0Span5p36_20_9))
            (.leaf leaf_adv320B0Span5p36_20_10)))))

private theorem support_adv320B0Span5p36_20 : ∀ j, ((model_adv320B0Span5p36_20.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_20_0_valid : leaf_adv320B0Span5p36_20_0.Valid model_adv320B0Span5p36_20 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p36_20_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_1_valid : leaf_adv320B0Span5p36_20_1.Valid model_adv320B0Span5p36_20 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_20_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_2_valid : leaf_adv320B0Span5p36_20_2.Valid model_adv320B0Span5p36_20 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span5p36_20_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_3_valid : leaf_adv320B0Span5p36_20_3.Valid model_adv320B0Span5p36_20 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p36_20_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_4_valid : leaf_adv320B0Span5p36_20_4.Valid model_adv320B0Span5p36_20 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B0Span5p36_20_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_5_valid : leaf_adv320B0Span5p36_20_5.Valid model_adv320B0Span5p36_20 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p36_20_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_6_valid : leaf_adv320B0Span5p36_20_6.Valid model_adv320B0Span5p36_20 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p36_20_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_7_valid : leaf_adv320B0Span5p36_20_7.Valid model_adv320B0Span5p36_20 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_20_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_8_valid : leaf_adv320B0Span5p36_20_8.Valid model_adv320B0Span5p36_20 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p36_20_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_9_valid : leaf_adv320B0Span5p36_20_9.Valid model_adv320B0Span5p36_20 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p36_20_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_20_10_valid : leaf_adv320B0Span5p36_20_10.Valid model_adv320B0Span5p36_20 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_20) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B0Span5p36_20_10 (by decide +kernel)

private theorem valid_adv320B0Span5p36_20 : tree_adv320B0Span5p36_20.Valid model_adv320B0Span5p36_20 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p36_20_0_valid,⟨leaf_adv320B0Span5p36_20_1_valid,⟨⟨leaf_adv320B0Span5p36_20_2_valid,leaf_adv320B0Span5p36_20_3_valid⟩,leaf_adv320B0Span5p36_20_4_valid⟩⟩⟩,⟨leaf_adv320B0Span5p36_20_5_valid,⟨leaf_adv320B0Span5p36_20_6_valid,⟨leaf_adv320B0Span5p36_20_7_valid,⟨⟨leaf_adv320B0Span5p36_20_8_valid,leaf_adv320B0Span5p36_20_9_valid⟩,leaf_adv320B0Span5p36_20_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p36_20 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_20.orders model_adv320B0Span5p36_20.signs := by
    simpa only [model_adv320B0Span5p36_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_20.orders model_adv320B0Span5p36_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_20.orders model_adv320B0Span5p36_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_20.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p36_2_1_valid
    · exact cap_adv320B0Span5p36_2_2_valid
    · exact cap_adv320B0Span5p36_2_3_valid
    · exact cap_adv320B0Span5p36_2_7_valid
    · exact cap_adv320B0Span5p36_20_4_valid
    · exact cap_adv320B0Span5p36_20_5_valid
    · exact cap_adv320B0Span5p36_2_9_valid
    · exact cap_adv320B0Span5p36_2_0_valid
  have hExtra : model_adv320B0Span5p36_20.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_20.extra.bound := by
    simp only [model_adv320B0Span5p36_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_20.signs i (model_adv320B0Span5p36_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_20 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_20 valid_adv320B0Span5p36_20
private def model_adv320B0Span5p36_21 : ChartReplay 64 52 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 91666522645952373172950643052507965532074621398986097590256483794774136834709276946623152380501116772535554130273937036389639258057221831761178766651659559899684034280770033256643810911295609690740168688003207277772273513175546263280121782829989149313015730729696082928589657749529481949747063222831500620880720496216099788309802342982655841384964771433728288010469822004966904020275986925769046610448039893038086624766176686852690041740157298456658644108298480667297367097724397142191659822360758774098693387192824871267807480481894959857664414898856427139977094607748424551287773722156499077531486906895383977224921134160305506541048346806783115004705942584860271320053787516889476952813094939160581734133295048756806510054126207696148707940028296014736061380697669202546223670592647077030448731724422678938358597450693139562628731437860910535902543531413968086229065392278484215426642626777227999751917368280394158799295050268850919109477345164685960629308872863263520170694641992155741477788920913130823090423647486264066988608797608967144949672012280448126489381683488500589342566809598992494465295864409581478751442918886928896791256201971529538100665204838877915676354651241075164017431471492102127418010630457336749984332333157450337238508735453034039581040294466888577853059623760635536500462745640099376983915234109920036526302123255973 j.val
  caps := ![cap_adv320B0Span5p36_2_1,cap_adv320B0Span5p36_20_4,cap_adv320B0Span5p36_2_2,cap_adv320B0Span5p36_2_3,cap_adv320B0Span5p36_2_7,cap_adv320B0Span5p36_20_5,cap_adv320B0Span5p36_2_4,cap_adv320B0Span5p36_2_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_21_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2231979366637904052901939141779064550098032938680759648073592458642002049298109793959967543697876595172093404038724989092679765930438511381202124786985994403465204322605993026612160460420149030327767512748135612481258931097340730136323780165341313 (-124184505126630789807/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3350385267139955132651499761428372747550883632719683977406089385607172472837181044356402376646460218459920895588329490665341643910443146675074026777463381040526373150950973748844019509690234109427339313942969247910383988403355268488415965390946435 (-48235798135385698359/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1964090844919700397563724368163605079716155153389005410870474714876585130219918156843245783194331396125346128802710406365909988462381717704121967701922925251468298840209005336719702146050840645246049447548121054354114211294144024695347791050318083 (-248375330544887436033/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2631495170481371949845808622791731999944053978237807273426670115272647655995877864105263341898608915366116452803554163938707791785406814370768335176478686771253995351760663716718698089124011180374290481104899590223778186205840930939244172958806147 (-7571683657157842479/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2332348038979082117352474485596245533370008874056035448587561678131190700821509314547924826595377729355884432288942713196717322587178971028444109295389492717213376754392324327138205765854917160059963988103151229172279320198080637091560482303267330 (-989723862904619498853/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3374087037004803121174735841779948963985740527608477101061070665476071575733634450865500447526412474761143810096829349310341874106410678643567586229795089264874410212450839418497442581320102668699366530346836642679903430419400220999856681358942339 (-1943081366558064735993/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3371755341754736825052458951124759739566338611455921036001318938962640249511219695714510238497587489512219609451104390441830426440575777286666115592185851345099125168220112243799545762442405434650083029215829934079239550257446301484964018972143745 (-2427173246030968083/625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2569864666598115879825790019599016968161031238081715262853784179692950454509546496945594979351655226263544924553103142674489237083268521505385617759167359941170746136064998410646857630768037617683232119731210968607568727492091231341366479636607107 (-1961443410360477351747/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1539274692891896368396314055890186502244194564232730559953718394185450499268074893427561160562459618387613232268619053602945472487495534211364184342094869471402717719393569275716751590229707449404369580371619961455329878776916371788324888865693955 (-123223512936029787501/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_9 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1396015919137208660558212285365861989096646570315703495912549058326022688482762212905900670197835138907029721984691396926987344631896768618735128160261451165508004204474166637006307538976396529949321512656802529845446969891580009690544852549865731 (-989900705923949704677/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_10 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3179525133236027838396428243785175604629713292801393934542641834960019911679414232620993072997318348118524842522669632556306414594710018934160922764998173642663047373501175416334157238398458056942238419631593855051492090848517486314816409758826625 (-961830913671096307503/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_11 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3278771573538766318191225374474361240616066352299403942018347740841027240922451409729134855238640613583221664489377107312456954800056879710853966743596494601573283861898713119192162062467881858182763633711810334111724640360658720641571944712687747 (-378599942988531485727/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_12 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1553802499102876439463098691105211476344727619788546256742428666117404116952635416454696007388171803785762969263775771329571094025693174107999550883448520180864110044773357329265328975638437907536520154614626082203123326777351422770456636510626051 (-7654706710392342147/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_13 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1863119785196532467624019360161845458366562435317541875994737247300459314226181943153201750365935197346600297528954371570325145791033542632494721116868590714795640276341739190584438411617777371131552541927290942242169138514435326514348420254003459 (-986685232849351252383/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_14 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1668387117745640669307771933347864649574116623158621645818189585362791895075006241316116663290489821660607297270612828463482408903698394863783455660380148524361016771945002853608542902428360067953698100275500298461253689418574170153882181113053322 (-491082716785941932517/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_15 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2245084202940748432230957645905213280043494482209166931768854319854846116102426400249080856714836046600048833467823170115668871679109683085479062787331152240247328644210316022350224357261126667675538211755568091453175026206027975402907232677363843 (-186383069441302646217/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_16 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3173586901726509415041416858754995608204881428194601375043361657507279413951115765918894125887773934035036422339652856135997126869571215918520691337774031453981344353277125356857940814777474909127715932186856404080153096634684627080097903505694851 (-913808326299049493571/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_17 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1067102562831094009615809368555180914969299215249960990953392439919462984269488265489852683614354026065007672301147995878346087879557404119854478666746494788791190172323085917740730648211471881607896276652848899273195162932397316678401482044252289 (-1962705413448774595479/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_18 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1856292415637480567876986194414547229023043105039959529156335081793205771885253500580681166196636697554115683526012340524406064103563985453546246466072500921205642313228866800257324642207364628942869081560012081737477490056031207472255676653072515 (-1937375733662575387689/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_19 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1706068900807649227409004597442623636214684959217569300559610624521703822358359714351450963160101024844108345970424164737688298095764704048347270405033741521942654325544357954787325184124758761605785655042852641898805825664513941872567815421174019 (-1939056532968808631649/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p36_21_20 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 982767495850814058856412009895770199410609683581983206072656987113362170859905284542364555730911302798541086624401154756632695383838609444602000869761914400757647291754038036811228357786334903714363224863599047824280539838367682678036982842266119 (-990704319583267464483/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_21 : ChartTree 52 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B0Span5p36_21_0)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p36_21_1)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p36_21_2)
            (.leaf leaf_adv320B0Span5p36_21_3))))
      (.split 1 true
        (.leaf leaf_adv320B0Span5p36_21_4)
        (.split 2 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv320B0Span5p36_21_5)
              (.leaf leaf_adv320B0Span5p36_21_6))
            (.split 0 true
              (.leaf leaf_adv320B0Span5p36_21_7)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p36_21_8)
                (.leaf leaf_adv320B0Span5p36_21_9))))
          (.split 0 false
            (.leaf leaf_adv320B0Span5p36_21_10)
            (.split 0 true
              (.leaf leaf_adv320B0Span5p36_21_11)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p36_21_12)
                (.leaf leaf_adv320B0Span5p36_21_13)))))))
    (.split 2 false
      (.leaf leaf_adv320B0Span5p36_21_14)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p36_21_15)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p36_21_16)
          (.split 0 false
            (.leaf leaf_adv320B0Span5p36_21_17)
            (.split 0 true
              (.leaf leaf_adv320B0Span5p36_21_18)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p36_21_19)
                (.leaf leaf_adv320B0Span5p36_21_20)))))))

private theorem support_adv320B0Span5p36_21 : ∀ j, ((model_adv320B0Span5p36_21.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_21_0_valid : leaf_adv320B0Span5p36_21_0.Valid model_adv320B0Span5p36_21 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p36_21_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_1_valid : leaf_adv320B0Span5p36_21_1.Valid model_adv320B0Span5p36_21 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_21_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_2_valid : leaf_adv320B0Span5p36_21_2.Valid model_adv320B0Span5p36_21 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv320B0Span5p36_21_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_3_valid : leaf_adv320B0Span5p36_21_3.Valid model_adv320B0Span5p36_21 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv320B0Span5p36_21_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_4_valid : leaf_adv320B0Span5p36_21_4.Valid model_adv320B0Span5p36_21 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p36_21_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_5_valid : leaf_adv320B0Span5p36_21_5.Valid model_adv320B0Span5p36_21 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p36_21_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_6_valid : leaf_adv320B0Span5p36_21_6.Valid model_adv320B0Span5p36_21 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p36_21_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_7_valid : leaf_adv320B0Span5p36_21_7.Valid model_adv320B0Span5p36_21 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_21_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_8_valid : leaf_adv320B0Span5p36_21_8.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p36_21_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_9_valid : leaf_adv320B0Span5p36_21_9.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p36_21_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_10_valid : leaf_adv320B0Span5p36_21_10.Valid model_adv320B0Span5p36_21 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false false) leaf_adv320B0Span5p36_21_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_11_valid : leaf_adv320B0Span5p36_21_11.Valid model_adv320B0Span5p36_21 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_21_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_12_valid : leaf_adv320B0Span5p36_21_12.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p36_21_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_13_valid : leaf_adv320B0Span5p36_21_13.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p36_21_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_14_valid : leaf_adv320B0Span5p36_21_14.Valid model_adv320B0Span5p36_21 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) leaf_adv320B0Span5p36_21_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_15_valid : leaf_adv320B0Span5p36_21_15.Valid model_adv320B0Span5p36_21 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p36_21_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_16_valid : leaf_adv320B0Span5p36_21_16.Valid model_adv320B0Span5p36_21 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p36_21_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_17_valid : leaf_adv320B0Span5p36_21_17.Valid model_adv320B0Span5p36_21 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p36_21_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_18_valid : leaf_adv320B0Span5p36_21_18.Valid model_adv320B0Span5p36_21 (((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p36_21_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_19_valid : leaf_adv320B0Span5p36_21_19.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p36_21_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p36_21_20_valid : leaf_adv320B0Span5p36_21_20.Valid model_adv320B0Span5p36_21 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_21) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p36_21_20 (by decide +kernel)

private theorem valid_adv320B0Span5p36_21 : tree_adv320B0Span5p36_21.Valid model_adv320B0Span5p36_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p36_21_0_valid,⟨leaf_adv320B0Span5p36_21_1_valid,⟨leaf_adv320B0Span5p36_21_2_valid,leaf_adv320B0Span5p36_21_3_valid⟩⟩⟩,⟨leaf_adv320B0Span5p36_21_4_valid,⟨⟨⟨leaf_adv320B0Span5p36_21_5_valid,leaf_adv320B0Span5p36_21_6_valid⟩,⟨leaf_adv320B0Span5p36_21_7_valid,⟨leaf_adv320B0Span5p36_21_8_valid,leaf_adv320B0Span5p36_21_9_valid⟩⟩⟩,⟨leaf_adv320B0Span5p36_21_10_valid,⟨leaf_adv320B0Span5p36_21_11_valid,⟨leaf_adv320B0Span5p36_21_12_valid,leaf_adv320B0Span5p36_21_13_valid⟩⟩⟩⟩⟩⟩,⟨leaf_adv320B0Span5p36_21_14_valid,⟨leaf_adv320B0Span5p36_21_15_valid,⟨leaf_adv320B0Span5p36_21_16_valid,⟨leaf_adv320B0Span5p36_21_17_valid,⟨leaf_adv320B0Span5p36_21_18_valid,⟨leaf_adv320B0Span5p36_21_19_valid,leaf_adv320B0Span5p36_21_20_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p36_21 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_21.orders model_adv320B0Span5p36_21.signs := by
    simpa only [model_adv320B0Span5p36_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_21.orders model_adv320B0Span5p36_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_21.orders model_adv320B0Span5p36_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_21.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p36_2_1_valid
    · exact cap_adv320B0Span5p36_20_4_valid
    · exact cap_adv320B0Span5p36_2_2_valid
    · exact cap_adv320B0Span5p36_2_3_valid
    · exact cap_adv320B0Span5p36_2_7_valid
    · exact cap_adv320B0Span5p36_20_5_valid
    · exact cap_adv320B0Span5p36_2_4_valid
    · exact cap_adv320B0Span5p36_2_6_valid
  have hExtra : model_adv320B0Span5p36_21.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_21.extra.bound := by
    simp only [model_adv320B0Span5p36_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_21.signs i (model_adv320B0Span5p36_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_21 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_21 valid_adv320B0Span5p36_21

private def model_adv320B0Span5p36_22 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_22_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 162070044729609945627561169798016727801896512044071835245429673929089203332491757533131496028357466971760217735156574656735694590152955169084228782883298661202065329935329873165661853751179388889226253357585413324834 (-473256961091601443673/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_22 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_22_0

private theorem support_adv320B0Span5p36_22 : ∀ j, ((model_adv320B0Span5p36_22.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_22_0_valid : leaf_adv320B0Span5p36_22_0.Valid model_adv320B0Span5p36_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_22_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_22 : tree_adv320B0Span5p36_22.Valid model_adv320B0Span5p36_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_22_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_22 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_22.orders model_adv320B0Span5p36_22.signs := by
    simpa only [model_adv320B0Span5p36_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_22.orders model_adv320B0Span5p36_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_22.orders model_adv320B0Span5p36_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_22.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_22.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_22.extra.bound := by
    simp only [model_adv320B0Span5p36_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_22.signs i (model_adv320B0Span5p36_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_22 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_22 valid_adv320B0Span5p36_22

private def model_adv320B0Span5p36_23 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p36_23_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 162070044729609936988862161343607372810499897663243030763759858334348549944605586824575500185139796470756415586527553514188465808821933273958351099454662867237821550186047729496595671534386732481854133943376307015714 (-1893027850965745470429/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p36_23 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p36_23_0

private theorem support_adv320B0Span5p36_23 : ∀ j, ((model_adv320B0Span5p36_23.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p36_23_0_valid : leaf_adv320B0Span5p36_23_0.Valid model_adv320B0Span5p36_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p36_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p36_23_0 (by decide +kernel)

private theorem valid_adv320B0Span5p36_23 : tree_adv320B0Span5p36_23.Valid model_adv320B0Span5p36_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p36_23_0_valid

theorem middlePrimal_replay_adv320B0Span5p36_23 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p36_23.orders model_adv320B0Span5p36_23.signs := by
    simpa only [model_adv320B0Span5p36_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p36_23.orders model_adv320B0Span5p36_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p36_23.orders model_adv320B0Span5p36_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p36_23.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p36_23.extra.eval (chartPoint p X)≤model_adv320B0Span5p36_23.extra.bound := by
    simp only [model_adv320B0Span5p36_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p36_23.signs i (model_adv320B0Span5p36_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p36_23 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p36_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p36_23 valid_adv320B0Span5p36_23
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 24) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 24 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 24 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p36_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_5 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_6 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_7 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_8 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_9 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_10 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_11 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_12 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_13 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_14 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_15 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_16 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_17 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_18 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_19 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_20 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_21 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_22 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p36_23 p ha hb X h

#print axioms solution
