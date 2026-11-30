-- Prove2me | solution 1 for Hlawka320.advB1Span3p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:28:16.752862+00:00
-- url     : https://prove2.me/submissions/7243908d-d011-48a8-843d-5490b82937e6

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩

private def model_adv320B1Span3p0_0 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2758922697784126878170831696293693981814831445371591 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_0_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 7 5538290713763736563189219358595502745950492698054981750352900518400481784451982523531963095673964949299200 (-2029989754191884823/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_0 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p0_0_0

private theorem support_adv320B1Span3p0_0 : ∀ j, ((model_adv320B1Span3p0_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_0_0_valid : leaf_adv320B1Span3p0_0_0.Valid model_adv320B1Span3p0_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p0_0_0 (by decide +kernel)

private theorem valid_adv320B1Span3p0_0 : tree_adv320B1Span3p0_0.Valid model_adv320B1Span3p0_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p0_0_0_valid

theorem middlePrimal_replay_adv320B1Span3p0_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_0.orders model_adv320B1Span3p0_0.signs := by
    simpa only [model_adv320B1Span3p0_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_0.orders model_adv320B1Span3p0_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_0.orders model_adv320B1Span3p0_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p0_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_0.extra.bound := by
    simp only [model_adv320B1Span3p0_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_0.signs i (model_adv320B1Span3p0_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_0 valid_adv320B1Span3p0_0

private def model_adv320B1Span3p0_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 154128511689030765977593313808580511337338595302023630172353794767853849297807 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 412271508432374708545953784789629072280561193331226202299442523015865929312885618790218522141924176196719649780561414651506695931603424373802207346010612988140033150775437526693019648 (-7835951803612379133/1953125000000000000:ℚ) true)

private def tree_adv320B1Span3p0_1 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p0_1_0

private theorem support_adv320B1Span3p0_1 : ∀ j, ((model_adv320B1Span3p0_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_1_0_valid : leaf_adv320B1Span3p0_1_0.Valid model_adv320B1Span3p0_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p0_1_0 (by decide +kernel)

private theorem valid_adv320B1Span3p0_1 : tree_adv320B1Span3p0_1.Valid model_adv320B1Span3p0_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p0_1_0_valid

theorem middlePrimal_replay_adv320B1Span3p0_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_1.orders model_adv320B1Span3p0_1.signs := by
    simpa only [model_adv320B1Span3p0_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_1.orders model_adv320B1Span3p0_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_1.orders model_adv320B1Span3p0_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p0_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_1.extra.bound := by
    simp only [model_adv320B1Span3p0_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_1.signs i (model_adv320B1Span3p0_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_1 valid_adv320B1Span3p0_1
private def cap_adv320B1Span3p0_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_2_0_valid : cap_adv320B1Span3p0_2_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_2_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_2_1_valid : cap_adv320B1Span3p0_2_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_2_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_2_2_valid : cap_adv320B1Span3p0_2_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_2_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_2_3_valid : cap_adv320B1Span3p0_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_2_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_2_4_valid : cap_adv320B1Span3p0_2_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_2_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p0_2 : ChartReplay 128 37 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3108408223997440661995151965836462121783146775819648043832780372883520685847071926803163565820419665132877921651628800931444029966437169481443340584867535701805092368922435266123573502981211673916819330966166448374152091993080713000254274773604167994823144438005667839949989799890312251457081830346417008013158754473733515560753492152513989464412172839411943412715076711916232262036848325703759349247292017184122699779956093722569109147220013557090444401148798354871975191666199959869614699412461574806046014814130334256727309474063795437952845208637834692161902732729720156036283709671633171287588672533067209825226483942970787184089996700609279731519493512325112525598623411755795933399941462601454059383814383269757456799404686099832074944515480038912532504804455425657235945529245653073611025821327669556058408528862459380667301123396559680280915083160428382178186715259478515660187545169301613887549681718178092756310960374014681866272738426636092265256 j.val
  caps := ![cap_adv320B1Span3p0_2_0,cap_adv320B1Span3p0_2_1,cap_adv320B1Span3p0_2_2,cap_adv320B1Span3p0_2_3,cap_adv320B1Span3p0_2_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_2_0 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 949741653866564068634382713057826360153454013007104042603474833701579074990787234314805446781746565634847378210760277262051964095818682962388105293926569535954024077379361994263148707442882888353080475268456226937488357381287529081352328480784896 (-399362371103897607/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_2_1 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 608483875372265117878290114325876919527998595118755295785104151676256883122718009267866708222282332282084301174281580581126530886075903892148256493736887801876805813803855320666330879596279297073950321223554654914262495488422829447824555134644357 (-194918968156137645957/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_2_2 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 1045793698505050314062587827386403861866399052948326069587126629265934340096636670328015038635228535511901194842330424204175048334128002967307804696346687237914986555859666922324609094872629256866974733794403303549315199620081218029200690777391360 (-124352829294879764307/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_2_3 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 796364246350774898400008519217759515682178524014586577613941344458374472740128608702111931480556649548928719279909355546691635221629684484843342718764047660083600332544151183442481265109161708914122857587014985508822130239411064346253906906996865 (-510181924944863412003/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_2_4 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 654059519598617264754337262008591569995566857016546507528628032602424537160797296365433674782838650392955196826752831638720753389914655408982358720888915987869703069247705172702568434426365716096756570552950232101947070070523831341649060761075841 (-243408696949438316373/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_2_5 : ReplayLeaf 37 5 := (decodeReplayLeaf 16 539476802381842685151520743636552014828527471544613684788607363949525651605515472777370166273209619979876019274120198108073872759341912322562453991359981262315355119287890576766726780191254042146554673187715701634847769662425601156076250580742404 (-1019651672924434686633/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_2 : ChartTree 37 5 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_adv320B1Span3p0_2_0)
      (.leaf leaf_adv320B1Span3p0_2_1))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B1Span3p0_2_2)
        (.leaf leaf_adv320B1Span3p0_2_3))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p0_2_4)
        (.leaf leaf_adv320B1Span3p0_2_5)))

private theorem support_adv320B1Span3p0_2 : ∀ j, ((model_adv320B1Span3p0_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_2_0_valid : leaf_adv320B1Span3p0_2_0.Valid model_adv320B1Span3p0_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_adv320B1Span3p0_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_2_1_valid : leaf_adv320B1Span3p0_2_1.Valid model_adv320B1Span3p0_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p0_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_2_2_valid : leaf_adv320B1Span3p0_2_2.Valid model_adv320B1Span3p0_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p0_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_2_3_valid : leaf_adv320B1Span3p0_2_3.Valid model_adv320B1Span3p0_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p0_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_2_4_valid : leaf_adv320B1Span3p0_2_4.Valid model_adv320B1Span3p0_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p0_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_2_5_valid : leaf_adv320B1Span3p0_2_5.Valid model_adv320B1Span3p0_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p0_2_5 (by decide +kernel)

private theorem valid_adv320B1Span3p0_2 : tree_adv320B1Span3p0_2.Valid model_adv320B1Span3p0_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p0_2_0_valid,leaf_adv320B1Span3p0_2_1_valid⟩,⟨⟨leaf_adv320B1Span3p0_2_2_valid,leaf_adv320B1Span3p0_2_3_valid⟩,⟨leaf_adv320B1Span3p0_2_4_valid,leaf_adv320B1Span3p0_2_5_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p0_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_2.orders model_adv320B1Span3p0_2.signs := by
    simpa only [model_adv320B1Span3p0_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_2.orders model_adv320B1Span3p0_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_2.orders model_adv320B1Span3p0_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_2_0_valid
    · exact cap_adv320B1Span3p0_2_1_valid
    · exact cap_adv320B1Span3p0_2_2_valid
    · exact cap_adv320B1Span3p0_2_3_valid
    · exact cap_adv320B1Span3p0_2_4_valid
  have hExtra : model_adv320B1Span3p0_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_2.extra.bound := by
    simp only [model_adv320B1Span3p0_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_2.signs i (model_adv320B1Span3p0_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_2 valid_adv320B1Span3p0_2
private def cap_adv320B1Span3p0_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_3_0_valid : cap_adv320B1Span3p0_3_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_3_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_3_4_valid : cap_adv320B1Span3p0_3_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_3_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p0_3 : ChartReplay 128 29 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3578719168656929747065050949308169218007054483690991748651654976659766919465085593868156227320781110440042962081302150017515786334279443777518745888939595615123938436894536129150809178445660311475837637561661330457015401593176344520560809939598553663072067777986669730124288131282012017425051812164385256361676169648225438578094761514612561429277246755892050176499462733582157007769949571768395944233938950378303131010024554247374863656092871365995512239353000601842762860124845653419415765191428246795630163274880072831834450481475125596106572519568732403012570633172921015440877600017540305651274928948573480045344918743711112817774218505802732689461411545597530392015326021435409025931072489147288442384064475572594878350470119058377168874210659075 j.val
  caps := ![cap_adv320B1Span3p0_3_0,cap_adv320B1Span3p0_2_3,cap_adv320B1Span3p0_2_4,cap_adv320B1Span3p0_2_0,cap_adv320B1Span3p0_3_4,cap_adv320B1Span3p0_2_1,cap_adv320B1Span3p0_2_2]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_3_0 : ReplayLeaf 29 7 := (decodeReplayLeaf 13 43001595724644313327750341883244985877854746360100202933625268188206995885625158272320576531420374728683478250434706759497602797014326365397936327031849530453653270080964769735333412238377063142056065 (-394869736698417768777/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_1 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 920167837744829150099831963155867191062178381864080306488353275552995918797518485030979425657653455335554016453782686194277540002202782356435196842531543337113032688949547319078977304766829166621829782962757889766324848603029258929288133081493633 (-2003781512643468741/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_2 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 1005339193550876284398161788454980307051293398303295262078665157722729041508935277373430212053646135852184427489732423397034784081546083817995050481566623676785471390393415467414615274940112685211921897236408033650273831652462711676870163517235458 (-1970626435062801894657/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_3 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 892217526855912958087303074989965100773517902966381157559083457323676075610240286896996098703880422474804209788002269306129923201398683768064149684987269303195785043493470370529348500294898617631362159261590551800130379044909099899421861352530178 (-388261934889794024601/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_4 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 926719708910692481165078056116126349586826418703309996652629282810151279539604392613227941790360367539634268907859742517216337035728393534508718178721801712359119135839003760651837899352347803629025372209790994391315456557112048700714399027134720 (-2003249807283076497/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_5 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 1029092067495088792751332987335261271785181549972114068224275300517954370029679565346372458547134211903620892013296877177031349518255296152039246314372704312212006660518871946619402713794500165906763752269797447999799245139038516270360700624654466 (-246622787433333307047/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_6 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 934784047240907726089226203009546187792000762019123031724811875676804688726486083940962981204992819350490402206689254500754383626330953378252245240783113377716714385763724519553718420995663400570242150404097705068141702017687153413376398148575361 (-48521238757478069559/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_7 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 879836456635280988217763204216553891721792852673421720581963958804970605222339801772966470596303760065159427718088270394491053820974118654281346228591636174720148903978467679179132217703071784065048106901614496557200055701368682180275275776729217 (-1006716824106915809397/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_8 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 1023536283078999381239932892604494920129221535005802017506387176261591672740599738131023859442263185025290098184094509878714645685888109672214841993184867561516499321023426031664071278789062409315580446248650138503469057952743538264394768091554050 (-49933101590427148341/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_3_9 : ReplayLeaf 29 7 := (decodeReplayLeaf 13 19190888251549850232431612020090620069944244475224958810432505200428336895961092508596122821234087917651705224470772448776615714343276410860645203430199648339021340122816448994703371651587327473860866 (-2026650646382687680281/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_3 : ChartTree 29 7 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B1Span3p0_3_0)
      (.split 0 true
        (.leaf leaf_adv320B1Span3p0_3_1)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_3_2)
          (.leaf leaf_adv320B1Span3p0_3_3))))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv320B1Span3p0_3_4)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p0_3_5)
          (.leaf leaf_adv320B1Span3p0_3_6)))
      (.split 0 true
        (.leaf leaf_adv320B1Span3p0_3_7)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_3_8)
          (.leaf leaf_adv320B1Span3p0_3_9))))

private theorem support_adv320B1Span3p0_3 : ∀ j, ((model_adv320B1Span3p0_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_3_0_valid : leaf_adv320B1Span3p0_3_0.Valid model_adv320B1Span3p0_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p0_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_1_valid : leaf_adv320B1Span3p0_3_1.Valid model_adv320B1Span3p0_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p0_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_2_valid : leaf_adv320B1Span3p0_3_2.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p0_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_3_valid : leaf_adv320B1Span3p0_3_3.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p0_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_4_valid : leaf_adv320B1Span3p0_3_4.Valid model_adv320B1Span3p0_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv320B1Span3p0_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_5_valid : leaf_adv320B1Span3p0_3_5.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p0_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_6_valid : leaf_adv320B1Span3p0_3_6.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p0_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_7_valid : leaf_adv320B1Span3p0_3_7.Valid model_adv320B1Span3p0_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p0_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_8_valid : leaf_adv320B1Span3p0_3_8.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p0_3_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_3_9_valid : leaf_adv320B1Span3p0_3_9.Valid model_adv320B1Span3p0_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p0_3_9 (by decide +kernel)

private theorem valid_adv320B1Span3p0_3 : tree_adv320B1Span3p0_3.Valid model_adv320B1Span3p0_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p0_3_0_valid,⟨leaf_adv320B1Span3p0_3_1_valid,⟨leaf_adv320B1Span3p0_3_2_valid,leaf_adv320B1Span3p0_3_3_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p0_3_4_valid,⟨leaf_adv320B1Span3p0_3_5_valid,leaf_adv320B1Span3p0_3_6_valid⟩⟩,⟨leaf_adv320B1Span3p0_3_7_valid,⟨leaf_adv320B1Span3p0_3_8_valid,leaf_adv320B1Span3p0_3_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p0_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_3.orders model_adv320B1Span3p0_3.signs := by
    simpa only [model_adv320B1Span3p0_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_3.orders model_adv320B1Span3p0_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_3.orders model_adv320B1Span3p0_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_3_0_valid
    · exact cap_adv320B1Span3p0_2_3_valid
    · exact cap_adv320B1Span3p0_2_4_valid
    · exact cap_adv320B1Span3p0_2_0_valid
    · exact cap_adv320B1Span3p0_3_4_valid
    · exact cap_adv320B1Span3p0_2_1_valid
    · exact cap_adv320B1Span3p0_2_2_valid
  have hExtra : model_adv320B1Span3p0_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_3.extra.bound := by
    simp only [model_adv320B1Span3p0_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_3.signs i (model_adv320B1Span3p0_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_3 valid_adv320B1Span3p0_3
private def cap_adv320B1Span3p0_4_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_4_3_valid : cap_adv320B1Span3p0_4_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_4_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_4_4 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_4_4_valid : cap_adv320B1Span3p0_4_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_4_4) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_4_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_4_5_valid : cap_adv320B1Span3p0_4_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_4_5) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_4_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_4_6_valid : cap_adv320B1Span3p0_4_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_4_6) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p0_4 : ChartReplay 128 82 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 40642186177817608589837115319800897513704342574476436965960613952736576310876680040564005143916701688144239149368721176103263914981693548089782443943258754969283189495846000517582979611562767250665479126630666760618346474131719650230250943065789121568815579290732039092174004133100545715636054995461311233358943686542866877886229294720238882651986583159295915462100981284137095148135691398743840385324047132588745987052359016347781432380177919294529416114436137488269351386010085528280792671854445020722169276337459131278007992348194949323827969512809470488458573492617445550986760476401455618977270809337073805026511218438858800774088676314151530449733068923371229697627652817608703973753755131231239588495001740019952434312346453846099071326062707144814000961720950354631008377197528848369364179879495517553495052695376180493316560519283508239568987145807115755049495664978596303262184162541831113520525720010135162600483697484387647175443198585553357264135481237673310752781232471051078925869759518286636903189592903924803085676493550614116477952428836815041022314612367144583973385213891354296781718220789597361496401556892960492025327515684080697206396941544824782538978155502217221956438354314903892453550942154290555750495273350186884128843558620936581579381514095748497698822648132069195560480814688098167218086377503870759768631574745812311966696918070588125771642562509976962708798118659537642100578815312327362025685999424406496960052243516097859753303923833197054150832140983153488540839782992844627016296955352471579917412404975042622666378790628507549334806887134363026138833180231885447312296690543759155511001924273182233019368033412900409749367234944398159007671408984950484399615685581523567772741210310724012957865388118131375771083413210025687783357238170628747073319758112252344541691792983821961553450596597233810375714447610384394267560447017838523738187772356926570409536683860627864650569549640454242803654105527891075648018773656757851343213943428209112376318109659007949256879420543215294966801877034348963127197249490461479092664494802170544721655662743186571701073323164743824950880462455205150 j.val
  caps := ![cap_adv320B1Span3p0_3_0,cap_adv320B1Span3p0_2_3,cap_adv320B1Span3p0_2_0,cap_adv320B1Span3p0_4_3,cap_adv320B1Span3p0_4_4,cap_adv320B1Span3p0_4_5,cap_adv320B1Span3p0_4_6,cap_adv320B1Span3p0_2_2,cap_adv320B1Span3p0_2_1,cap_adv320B1Span3p0_2_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_4_0 : ReplayLeaf 82 10 := (decodeReplayLeaf 13 64999534332607867572721250147836302438209462791182154777867202884733561752998926416629657351205524032264727087351394126796218582136137587467064509365060599740959376869458998222304644121771556235317377 (-2041419281048285431839/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_1 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 1039511282844297036522634548814311881982674105306567599631810920730086482671446499981673908923051785938707956351782395543628737244975478138025703987183314656574740385748277951265622431569543797704758872771935421672588590519297720643147259238568065 (-399344803760299680231/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_2 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 594584034629888113123149249196369754236712036545948423495424883640187078167449699975263718913102304818678742680253709992921507403384191459091624319658817352532750560371082393175380169602840456291275692099221227379730490854908808145610981893783681 (-990270753293844232437/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_3 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 747677009655023831061119394021507188122582948556418416696918606868001028091171147155012194915517968712327220486456336029635376882951302212415969872432055907283966502999712315938022166057434608577160517620394424989190357046751691093798700244500994 (-1009040131825451474871/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_4 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 603920088337723668479071821439821079943837399525574712988614186452728810798762221669446046648027169570505699219620442328926412688630701135332022398493726821047957837786343944873367181557045891693179280300454614876653344406441970413085201870987393 (-198593102356859669967/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_5 : ReplayLeaf 82 10 := (decodeReplayLeaf 15 114967577943795665585566497342660391101463761825917785024585093709548111569789535858094237494942319577434170402838558137269775468777552691404629478624952720828851070008235389047785477402270265678810919002101768901490652072466174081 (-251749371663751097709/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_6 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 482318504522402235337764370098397007117287013503362661500617714610125088703453954717248150668495445337918874656876635193337232168310178360888212713255516927183710800579745389061970329324931177305223008114079698914672364015480981088165852647063681 (-2023200321070562897337/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_7 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 1016543150848654325788205226036458669301143958115074173868983578588473333042893219487751906123090317950407496970698326050992057414499898942889660520866443096847263371045547259372353013002352577131283761724557010118335305285459811896655024096624901 (-254005421542284957429/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_8 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 886431513613369899560416634958785525734137858304605879106724792990132669921838619033871130783115478429072077048052499834334818574147286656094329451854227747010962421543026843318952576381551915461110387386793797763284981478488651332422918301851911 (-403435896236161487661/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_9 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 999220326572249142786356641657408711339918795038058319322628908245362168880083327970084972109155236718867325221904622175718986492645999439918174318864065959535269963085412114134291341742699263172561422391426830491257642295881020528854361128353922 (-499126569837432267/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_10 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 594584034629888142808406090135963834934139880092331480265343114501820743989217051500918314831504474506142508978799085052268083642964964970227994590126293751020690804151550555591782468536770471982106793742532699609289383073227694860083239216972034 (-495263422234506050511/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_11 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 497172418314240820416820287646198353060326512740736383364629861504276764602892646109163936580763245448472618118820636198151182651722313623770005892930282541826819887602235159713617544803038963506631932058470963740250451548949390289660194307932418 (-403901198842149081261/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_12 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 605976285194600319826065891723968278966896182710619434281395596593604723219902745858286622075250832828066756708773230553563604921518756937252465754823078321864249772556384868332551526047281900386292359905759379881848313725989585586390971975958786 (-31027345115508055041/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_13 : ReplayLeaf 82 10 := (decodeReplayLeaf 15 1043939507377743775639656844235079001639066718151944490901693625833382136925058155047172856773975405686774393402258827938802440589813065146913233167346602862234626145704748727478814379347390138172928399496647791050558574214565298434 (-80565245449608278601/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_14 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 502378184066466143069795279077213681903665541505199343553623554949911844876571236602022669952267807758890163478872737803515448620326180826947523950397269433592154050664705579517382075788526243664291015576245514910480987539662565973140040330604802 (-2023216179763825322367/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_15 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 1008200110352689940824396074638443870161770897557004993031484899700097250553793587078024753109690255758778151995639552967750215432001706086181545167229079168331615287025578986685834952385441102663377632304400138827411493466726830510069866479894786 (-508012108107741140457/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_16 : ReplayLeaf 82 10 := (decodeReplayLeaf 12 9069725981743868136369685268265659159116652117084329280866095677218762123192532890743152974675898215044966159706959039207765431606638088074883462674455546695182623412354500747923644546 (-2019605532712103706153/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_17 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 937333208321053093248126486632783435790950517450022882465941189953452259136911461508091420674917083641148117617534252517366153694156892089322209586435119782403341300769166826296793351810518580758834862162249429820649575830402056552880604822339841 (-2038047122052484455153/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_18 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 1070602124343373935754284094891719266971833381248734190540713171382367172895484272745065743158547420246149920890195868471644291170058494933338812956286217917476296972272549651935229018120433318564141642635320494679233205853116408241418567285653633 (-15757333987945436631/3906250000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_19 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 1064829030378794464424836122143201237672227215447322664105880746618517352582802168866880739049865224864337666974488769882350793138301897176307890033697310878020364134176332066062105681337392491020073644082591548156833957176040302894440821106639113 (-63811031574568603713/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_20 : ReplayLeaf 82 10 := (decodeReplayLeaf 12 4934645137794733275172454882312293413724364928183667309696300777208301026186859087463658034969146817857538806253125838152959212584213230783982952608867127141183305560908156067631771913 (-508550537975692034643/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_21 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 210679589342743329698295894068419580522639862183453919018307412593930839956468453982245586244205431005926530831319242566829536800524297055301406158596288922564414751073311446358216375567059717999624060210527463747232634624947169209396292010823945 (-2017593895407424251633/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_22 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 552330311843817460487576081986520121456477720603449426362209459311983410913237407701405959214279144127016053088228007754188138195246842300792859991326437287206253004229403881926640733885851431668762687140042861310680124836451923152101434626687241 (-2032654750849462736667/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_23 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 145749720661781557443095826774486451490132404148819324518404006716474028060212258670549395472742133566234151796225156824362443842404698933056599185763882704973030333477245356525936019327916817585947813208076215051055417677887162357914983211434243 (-31758594908447179899/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_4_24 : ReplayLeaf 82 10 := (decodeReplayLeaf 16 122402996518553187975007127145907451026004539605300020535615017263519812027874910635415115235182711507957611273978216240936434103010773015187878837545612871007372165237003839522986061854809961664649895500785308001212223826486259976902952543879297 (-407978407187410001997/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_4 : ChartTree 82 10 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B1Span3p0_4_0)
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p0_4_1)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p0_4_2)
            (.split 2 true
              (.leaf leaf_adv320B1Span3p0_4_3)
              (.split 0 false
                (.leaf leaf_adv320B1Span3p0_4_4)
                (.split 2 false
                  (.leaf leaf_adv320B1Span3p0_4_5)
                  (.split 0 true
                    (.leaf leaf_adv320B1Span3p0_4_6)
                    (.leaf leaf_adv320B1Span3p0_4_7)))))))
        (.leaf leaf_adv320B1Span3p0_4_8)))
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_4_9)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p0_4_10)
            (.split 2 true
              (.leaf leaf_adv320B1Span3p0_4_11)
              (.split 1 false
                (.leaf leaf_adv320B1Span3p0_4_12)
                (.split 2 false
                  (.leaf leaf_adv320B1Span3p0_4_13)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p0_4_14)
                    (.leaf leaf_adv320B1Span3p0_4_15)))))))
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_4_16)
          (.leaf leaf_adv320B1Span3p0_4_17)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p0_4_18)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_4_19)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p0_4_20)
            (.split 2 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p0_4_21)
                (.leaf leaf_adv320B1Span3p0_4_22))
              (.split 0 false
                (.leaf leaf_adv320B1Span3p0_4_23)
                (.leaf leaf_adv320B1Span3p0_4_24)))))))

private theorem support_adv320B1Span3p0_4 : ∀ j, ((model_adv320B1Span3p0_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_4_0_valid : leaf_adv320B1Span3p0_4_0.Valid model_adv320B1Span3p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p0_4_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_1_valid : leaf_adv320B1Span3p0_4_1.Valid model_adv320B1Span3p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p0_4_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_2_valid : leaf_adv320B1Span3p0_4_2.Valid model_adv320B1Span3p0_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_adv320B1Span3p0_4_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_3_valid : leaf_adv320B1Span3p0_4_3.Valid model_adv320B1Span3p0_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p0_4_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_4_valid : leaf_adv320B1Span3p0_4_4.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p0_4_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_5_valid : leaf_adv320B1Span3p0_4_5.Valid model_adv320B1Span3p0_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p0_4_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_6_valid : leaf_adv320B1Span3p0_4_6.Valid model_adv320B1Span3p0_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B1Span3p0_4_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_7_valid : leaf_adv320B1Span3p0_4_7.Valid model_adv320B1Span3p0_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B1Span3p0_4_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_8_valid : leaf_adv320B1Span3p0_4_8.Valid model_adv320B1Span3p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv320B1Span3p0_4_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_9_valid : leaf_adv320B1Span3p0_4_9.Valid model_adv320B1Span3p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv320B1Span3p0_4_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_10_valid : leaf_adv320B1Span3p0_4_10.Valid model_adv320B1Span3p0_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p0_4_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_11_valid : leaf_adv320B1Span3p0_4_11.Valid model_adv320B1Span3p0_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p0_4_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_12_valid : leaf_adv320B1Span3p0_4_12.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p0_4_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_13_valid : leaf_adv320B1Span3p0_4_13.Valid model_adv320B1Span3p0_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p0_4_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_14_valid : leaf_adv320B1Span3p0_4_14.Valid model_adv320B1Span3p0_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p0_4_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_15_valid : leaf_adv320B1Span3p0_4_15.Valid model_adv320B1Span3p0_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span3p0_4_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_16_valid : leaf_adv320B1Span3p0_4_16.Valid model_adv320B1Span3p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_adv320B1Span3p0_4_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_17_valid : leaf_adv320B1Span3p0_4_17.Valid model_adv320B1Span3p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv320B1Span3p0_4_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_18_valid : leaf_adv320B1Span3p0_4_18.Valid model_adv320B1Span3p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p0_4_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_19_valid : leaf_adv320B1Span3p0_4_19.Valid model_adv320B1Span3p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_adv320B1Span3p0_4_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_20_valid : leaf_adv320B1Span3p0_4_20.Valid model_adv320B1Span3p0_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p0_4_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_21_valid : leaf_adv320B1Span3p0_4_21.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span3p0_4_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_22_valid : leaf_adv320B1Span3p0_4_22.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p0_4_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_23_valid : leaf_adv320B1Span3p0_4_23.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p0_4_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_4_24_valid : leaf_adv320B1Span3p0_4_24.Valid model_adv320B1Span3p0_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p0_4_24 (by decide +kernel)

private theorem valid_adv320B1Span3p0_4 : tree_adv320B1Span3p0_4.Valid model_adv320B1Span3p0_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p0_4_0_valid,⟨⟨leaf_adv320B1Span3p0_4_1_valid,⟨leaf_adv320B1Span3p0_4_2_valid,⟨leaf_adv320B1Span3p0_4_3_valid,⟨leaf_adv320B1Span3p0_4_4_valid,⟨leaf_adv320B1Span3p0_4_5_valid,⟨leaf_adv320B1Span3p0_4_6_valid,leaf_adv320B1Span3p0_4_7_valid⟩⟩⟩⟩⟩⟩,leaf_adv320B1Span3p0_4_8_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p0_4_9_valid,⟨leaf_adv320B1Span3p0_4_10_valid,⟨leaf_adv320B1Span3p0_4_11_valid,⟨leaf_adv320B1Span3p0_4_12_valid,⟨leaf_adv320B1Span3p0_4_13_valid,⟨leaf_adv320B1Span3p0_4_14_valid,leaf_adv320B1Span3p0_4_15_valid⟩⟩⟩⟩⟩⟩,⟨leaf_adv320B1Span3p0_4_16_valid,leaf_adv320B1Span3p0_4_17_valid⟩⟩,⟨leaf_adv320B1Span3p0_4_18_valid,⟨leaf_adv320B1Span3p0_4_19_valid,⟨leaf_adv320B1Span3p0_4_20_valid,⟨⟨leaf_adv320B1Span3p0_4_21_valid,leaf_adv320B1Span3p0_4_22_valid⟩,⟨leaf_adv320B1Span3p0_4_23_valid,leaf_adv320B1Span3p0_4_24_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p0_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_4.orders model_adv320B1Span3p0_4.signs := by
    simpa only [model_adv320B1Span3p0_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_4.orders model_adv320B1Span3p0_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_4.orders model_adv320B1Span3p0_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_3_0_valid
    · exact cap_adv320B1Span3p0_2_3_valid
    · exact cap_adv320B1Span3p0_2_0_valid
    · exact cap_adv320B1Span3p0_4_3_valid
    · exact cap_adv320B1Span3p0_4_4_valid
    · exact cap_adv320B1Span3p0_4_5_valid
    · exact cap_adv320B1Span3p0_4_6_valid
    · exact cap_adv320B1Span3p0_2_2_valid
    · exact cap_adv320B1Span3p0_2_1_valid
    · exact cap_adv320B1Span3p0_2_4_valid
  have hExtra : model_adv320B1Span3p0_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_4.extra.bound := by
    simp only [model_adv320B1Span3p0_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_4.signs i (model_adv320B1Span3p0_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_4 valid_adv320B1Span3p0_4
private def model_adv320B1Span3p0_5 : ChartReplay 128 50 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 14952702080680086139648704701594974870928109457496203557593053979742641469218108917805427117449577104831442845851203278941941405806442954213840610522005252253782373463382426097276922015906036525333527795401288474494664035632090538242362346590607107804720199065904630246146518680087330222365334256066167705952240599597572201051379899259950165594858374325782423820551543743719833850310351592905302376368680372739136241462362316958214628991800936731415454918445076902805417336452266230018690666751160152863957460380646242485266388364077691462557433853890225845293749452633112880562750040165538650007569379157701373047198904882501680789770824260043947479607042022679608845761245798863112362568064978059490664490941056932211984060777545529679506466008523411761846187909970639077591106395895748624460042522837181851555003694315434197000904655874804499077215106957993781824847066989028834667699391713671759496647602943401939067750800330994907603706161448984993588766774497494631595883167463001105686669988972401499882601796678231634831394465033769365541878653873833032237539365956837518788941122686529967434642016234293684015948892984779759114697087644789056619163975153637443882468531439407978017363587730197891035757272686522380321064264327192709255956757741911229117317301103019562393957459521656454 j.val
  caps := ![cap_adv320B1Span3p0_3_0,cap_adv320B1Span3p0_2_3,cap_adv320B1Span3p0_2_4,cap_adv320B1Span3p0_2_0,cap_adv320B1Span3p0_2_1,cap_adv320B1Span3p0_4_3,cap_adv320B1Span3p0_4_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_5_0 : ReplayLeaf 50 7 := (decodeReplayLeaf 13 73456144054723052216209089468730724989886219288410769173562211706757253327392117548278366352816056219560779493991825610053970305065050757704017566227234992129094454538458322401464100578335285225599105 (-249753655083504196821/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_1 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1807905343778933986579481557152998715750327200627762906064374418920687727894463553164200969888725201607025361299376411157613569097508663390031764861268962544887810685463321832078592417640585346388578630679574706285106948907858423545443867509190787 (-78344728490889697029/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_2 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 945743111289865509985719462220088595461916876352694555166867261660667552895818950799370895485156732754121030142705090796346980668843591320311870111258520941137091188505553476789668743813601421746158008902514732692607321056484787255332000897904898 (-1992975224453115729813/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_3 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 819400152461864376497700422429804229033363661368335663137979951771277939955889433689324754680229872377935272357636355029055338744581477016817048723014405569582576900596286442869366770281153436706843850987823660687181060526621405471278325301825669 (-123677924046199233147/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_4 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1902696847173361243754650944697294165863832221265838087226123869336883598892754928778143322301838487732623297583222569757913855009289125794618580950229462014239526568089885257247431720162916332044556768888180443430636846632720586627523076841197697 (-1960589210924169273879/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_5 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 842493075305741401629274127027413185222611962655506677621962574058467364266903329295249825089967079389866884496040349940688182396512929880243727744900352232270050460456154958360774050512922006816730759526697604397549214454183914574437725668249859 (-498270370442788264779/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_6 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 996183150185796647574563874027910358565378650014210708649312919716024550657193696469674773197909817650366411807594982318558426921958188866701864306236289492854287874769960357017409753577080926989857358215772737719206318127985909901715695026143361 (-1979009121901743106953/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_7 : ReplayLeaf 50 7 := (decodeReplayLeaf 11 1962669718538266798390614437069412078703854349814998913721011086698304593310228069249679782688264523930560922407230934623712278677976133126406380441194603049274981974273 (-985525112494373946483/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_8 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 2033112452097831815823248204817562212024178023685857444194458480427467508718745345152119835362419521590282256786078063853019890173944760169384902838785310530738925813118892666074566800684096382603409020877324846564039004383416217096443175924629761 (-253614267104625148341/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_9 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 1846275469096480133501636881064405057234309436597151590871765577897082272465919201244784523087272671590022889264468676122072596262907689145538933288302979571592973899027320620035566329074135477635094383131889513303206037659770811633906341275574530 (-405767101291522720821/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_10 : ReplayLeaf 50 7 := (decodeReplayLeaf 12 2557279358541654596090668486703917577352993637727651923381328341619408416396289939001587785707302565633750405801641796641712455416888317408459365162367515089277272986521416496705384706 (-1997074219981552217721/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_11 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 168853192512866857531157084065819872071782628142353206568146878890370962591830293124668950698292866285130013062017571437037025822107432570921529916364249379325732863933064381316181468234696634706264371023156265482215665426071377311500282517614721 (-2007020544064194943353/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_12 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 896544208674116366445865371595001254681485784919713286122652370605534297064123552097867532242603887983210065695022982347565684276567084413327029419133564799233318998596768250034797338081206837903527776937042375116326195928474289937739131332989057 (-2032717294499571039033/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_13 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 137781104804382218133270564696299994751654928333068319050157382720350616851731883599561225346225609378084780234120615406368363392477552516989680917184354806799856636089699343309222728919195169913556256179233277799069574092229740898954115480256773 (-203252337763253092071/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_5_14 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 68400805334238087595381144601316000249635227241489601811063956088368178114272811274206411893221292288612759893959659432915548492595318996607539758678988026838181285962166167455505144901390836924397252520393956008614562809367214565522942425903233 (-407920349270349617643/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_5 : ChartTree 50 7 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B1Span3p0_5_0)
      (.split 0 true
        (.leaf leaf_adv320B1Span3p0_5_1)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_5_2)
          (.leaf leaf_adv320B1Span3p0_5_3))))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv320B1Span3p0_5_4)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p0_5_5)
          (.leaf leaf_adv320B1Span3p0_5_6)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_5_7)
          (.leaf leaf_adv320B1Span3p0_5_8))
        (.split 1 true
          (.leaf leaf_adv320B1Span3p0_5_9)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p0_5_10)
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv320B1Span3p0_5_11)
                (.leaf leaf_adv320B1Span3p0_5_12))
              (.split 0 false
                (.leaf leaf_adv320B1Span3p0_5_13)
                (.leaf leaf_adv320B1Span3p0_5_14)))))))

private theorem support_adv320B1Span3p0_5 : ∀ j, ((model_adv320B1Span3p0_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_5_0_valid : leaf_adv320B1Span3p0_5_0.Valid model_adv320B1Span3p0_5 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p0_5_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_1_valid : leaf_adv320B1Span3p0_5_1.Valid model_adv320B1Span3p0_5 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p0_5_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_2_valid : leaf_adv320B1Span3p0_5_2.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p0_5_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_3_valid : leaf_adv320B1Span3p0_5_3.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p0_5_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_4_valid : leaf_adv320B1Span3p0_5_4.Valid model_adv320B1Span3p0_5 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv320B1Span3p0_5_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_5_valid : leaf_adv320B1Span3p0_5_5.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p0_5_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_6_valid : leaf_adv320B1Span3p0_5_6.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p0_5_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_7_valid : leaf_adv320B1Span3p0_5_7.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p0_5_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_8_valid : leaf_adv320B1Span3p0_5_8.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p0_5_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_9_valid : leaf_adv320B1Span3p0_5_9.Valid model_adv320B1Span3p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p0_5_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_10_valid : leaf_adv320B1Span3p0_5_10.Valid model_adv320B1Span3p0_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p0_5_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_11_valid : leaf_adv320B1Span3p0_5_11.Valid model_adv320B1Span3p0_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p0_5_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_12_valid : leaf_adv320B1Span3p0_5_12.Valid model_adv320B1Span3p0_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p0_5_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_13_valid : leaf_adv320B1Span3p0_5_13.Valid model_adv320B1Span3p0_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p0_5_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_5_14_valid : leaf_adv320B1Span3p0_5_14.Valid model_adv320B1Span3p0_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p0_5_14 (by decide +kernel)

private theorem valid_adv320B1Span3p0_5 : tree_adv320B1Span3p0_5.Valid model_adv320B1Span3p0_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p0_5_0_valid,⟨leaf_adv320B1Span3p0_5_1_valid,⟨leaf_adv320B1Span3p0_5_2_valid,leaf_adv320B1Span3p0_5_3_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p0_5_4_valid,⟨leaf_adv320B1Span3p0_5_5_valid,leaf_adv320B1Span3p0_5_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p0_5_7_valid,leaf_adv320B1Span3p0_5_8_valid⟩,⟨leaf_adv320B1Span3p0_5_9_valid,⟨leaf_adv320B1Span3p0_5_10_valid,⟨⟨leaf_adv320B1Span3p0_5_11_valid,leaf_adv320B1Span3p0_5_12_valid⟩,⟨leaf_adv320B1Span3p0_5_13_valid,leaf_adv320B1Span3p0_5_14_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p0_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_5.orders model_adv320B1Span3p0_5.signs := by
    simpa only [model_adv320B1Span3p0_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_5.orders model_adv320B1Span3p0_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_5.orders model_adv320B1Span3p0_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_3_0_valid
    · exact cap_adv320B1Span3p0_2_3_valid
    · exact cap_adv320B1Span3p0_2_4_valid
    · exact cap_adv320B1Span3p0_2_0_valid
    · exact cap_adv320B1Span3p0_2_1_valid
    · exact cap_adv320B1Span3p0_4_3_valid
    · exact cap_adv320B1Span3p0_4_6_valid
  have hExtra : model_adv320B1Span3p0_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_5.extra.bound := by
    simp only [model_adv320B1Span3p0_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_5.signs i (model_adv320B1Span3p0_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_5 valid_adv320B1Span3p0_5
private def cap_adv320B1Span3p0_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_6_2_valid : cap_adv320B1Span3p0_6_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_6_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p0_6_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p0_6_3_valid : cap_adv320B1Span3p0_6_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p0_6_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p0_6 : ChartReplay 128 10 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3327013299789996213288775360609916758682944782179892347250758488918467079171347814377402925640924777028258093365822849656962914679177085187208503522938270385265160204215477541100256712248718695095023795579743783470113283616132637544165309900685028228384214556 j.val
  caps := ![cap_adv320B1Span3p0_3_0,cap_adv320B1Span3p0_3_4,cap_adv320B1Span3p0_6_2,cap_adv320B1Span3p0_6_3,cap_adv320B1Span3p0_2_2]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_6_0 : ReplayLeaf 10 5 := (decodeReplayLeaf 16 927482597483835662474791969905940761979271886429772201825463197810392504144991815093553367864309738640662244252013611833576479897173409029569081154302284282859135707190701285067329933064557760598666673176231478547084422439250578888887687173668997 (-1984013753960002191/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_6_1 : ReplayLeaf 10 5 := (decodeReplayLeaf 16 884702830871645646654319753535493634535130242706347296686698733536658456723710118656399023368392190344908553720381222011727227214826362164240687299602042744314460044150012667790078868619662988769821639220262669212448217934848488673421694023889026 (-998570752618397609787/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_6_2 : ReplayLeaf 10 5 := (decodeReplayLeaf 13 75461648378519253384569477917571680933005102324147730456689577763337438071363621639204330845496585461683722159388181529065320823378793527764811436063280831534195944133232514437689435245798529885020419 (-407723067064309456263/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_6 : ChartTree 10 5 :=
  .split 1 false
    (.leaf leaf_adv320B1Span3p0_6_0)
    (.split 0 true
      (.leaf leaf_adv320B1Span3p0_6_1)
      (.leaf leaf_adv320B1Span3p0_6_2))

private theorem support_adv320B1Span3p0_6 : ∀ j, ((model_adv320B1Span3p0_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_6_0_valid : leaf_adv320B1Span3p0_6_0.Valid model_adv320B1Span3p0_6 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv320B1Span3p0_6_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_6_1_valid : leaf_adv320B1Span3p0_6_1.Valid model_adv320B1Span3p0_6 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false) leaf_adv320B1Span3p0_6_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_6_2_valid : leaf_adv320B1Span3p0_6_2.Valid model_adv320B1Span3p0_6 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p0_6_2 (by decide +kernel)

private theorem valid_adv320B1Span3p0_6 : tree_adv320B1Span3p0_6.Valid model_adv320B1Span3p0_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p0_6_0_valid,⟨leaf_adv320B1Span3p0_6_1_valid,leaf_adv320B1Span3p0_6_2_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p0_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_6.orders model_adv320B1Span3p0_6.signs := by
    simpa only [model_adv320B1Span3p0_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_6.orders model_adv320B1Span3p0_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_6.orders model_adv320B1Span3p0_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_3_0_valid
    · exact cap_adv320B1Span3p0_3_4_valid
    · exact cap_adv320B1Span3p0_6_2_valid
    · exact cap_adv320B1Span3p0_6_3_valid
    · exact cap_adv320B1Span3p0_2_2_valid
  have hExtra : model_adv320B1Span3p0_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_6.extra.bound := by
    simp only [model_adv320B1Span3p0_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_6.signs i (model_adv320B1Span3p0_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_6 valid_adv320B1Span3p0_6
private def model_adv320B1Span3p0_7 : ChartReplay 128 12 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 21083315799111415649880874101929790038680728850034562575436145026993687737362886744891135939868181086758844129723310195894320831106159325347033629293177340670350851424206583329028007915892716122745559152400848865604487487885488664059820283557722404114845631742378868584141333242975112330982212713923514567383861 j.val
  caps := ![cap_adv320B1Span3p0_6_2,cap_adv320B1Span3p0_6_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_7_0 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 509324796477370635314523822159757962941491792648920589195063743651114453130259662584308814977367197697755919080416746671685461957352966521096336377928975745033854202648654867757473541575103756657165093500869692718302633552640244342114590067491328 (-2032094327061594039651/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p0_7_1 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 1082584780701642941820822532137075753366950893224631480869847615274575118607465851692986413203083392081463217948427159650145228556666308383186783644319523133636834339547935660776152329914553453761798806024648429385127094521589577054513958283620865 (-2006724631519492866063/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_7 : ChartTree 12 2 :=
  .split 1 true
    (.leaf leaf_adv320B1Span3p0_7_0)
    (.leaf leaf_adv320B1Span3p0_7_1)

private theorem support_adv320B1Span3p0_7 : ∀ j, ((model_adv320B1Span3p0_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_7_0_valid : leaf_adv320B1Span3p0_7_0.Valid model_adv320B1Span3p0_7 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_adv320B1Span3p0_7_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p0_7_1_valid : leaf_adv320B1Span3p0_7_1.Valid model_adv320B1Span3p0_7 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p0_7_1 (by decide +kernel)

private theorem valid_adv320B1Span3p0_7 : tree_adv320B1Span3p0_7.Valid model_adv320B1Span3p0_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p0_7_0_valid,leaf_adv320B1Span3p0_7_1_valid⟩

theorem middlePrimal_replay_adv320B1Span3p0_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_7.orders model_adv320B1Span3p0_7.signs := by
    simpa only [model_adv320B1Span3p0_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_7.orders model_adv320B1Span3p0_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_7.orders model_adv320B1Span3p0_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p0_6_2_valid
    · exact cap_adv320B1Span3p0_6_3_valid
  have hExtra : model_adv320B1Span3p0_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_7.extra.bound := by
    simp only [model_adv320B1Span3p0_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_7.signs i (model_adv320B1Span3p0_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_7 valid_adv320B1Span3p0_7

private def model_adv320B1Span3p0_8 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 184139635482399531363723921438235181889226313084951990033304658276288595452478 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p0_8_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 2353846617537691872679476808487708557049805080897370538484290006528257946089876191322822470395494591985055734054846927296246100109733093553184655798093415558020431519744 (-246343133179630456731/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p0_8 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p0_8_0

private theorem support_adv320B1Span3p0_8 : ∀ j, ((model_adv320B1Span3p0_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p0_8_0_valid : leaf_adv320B1Span3p0_8_0.Valid model_adv320B1Span3p0_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p0_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p0_8_0 (by decide +kernel)

private theorem valid_adv320B1Span3p0_8 : tree_adv320B1Span3p0_8.Valid model_adv320B1Span3p0_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p0_8_0_valid

theorem middlePrimal_replay_adv320B1Span3p0_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p0_8.orders model_adv320B1Span3p0_8.signs := by
    simpa only [model_adv320B1Span3p0_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p0_8.orders model_adv320B1Span3p0_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p0_8.orders model_adv320B1Span3p0_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p0_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p0_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p0_8.extra.bound := by
    simp only [model_adv320B1Span3p0_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p0_8.signs i (model_adv320B1Span3p0_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p0_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p0_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p0_8 valid_adv320B1Span3p0_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p0_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p0_8 p ha hb X h

#print axioms solution
