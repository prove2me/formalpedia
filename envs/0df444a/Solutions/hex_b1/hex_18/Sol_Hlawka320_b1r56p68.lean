-- Prove2me | solution 1 for Hlawka320.b1r56p68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:57:17.248933+00:00
-- url     : https://prove2.me/submissions/30723c9a-965b-4727-86b0-3955945ceae5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative33d10n128 : Array (ℕ × ℕ) := #[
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

def supportGridRelative33d10n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative33d10n128[i.val]!⟩

theorem supportGridValidRelative33d10n128 : supportGridRelative33d10n128.Valid (33/23:ℚ) (33/23:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (263/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1173593981437/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1620738521469/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6173593981437/5000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6173593981437/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(263/80:ℚ)) ⟨6173593981437, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13967926484343/10000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13967926484343/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(263/80:ℚ)) ⟨13967926484343, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (263/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(408340481/341900000:ℚ),(382364577/170950000:ℚ),(71317/100000:ℚ),(1173593981437/5000000000000:ℚ),(1620738521469/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560680_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_0_valid : cap_relativeHlawka320Band1BoxCap560680_0.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_0) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(130557/50000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_1_valid : cap_relativeHlawka320Band1BoxCap560680_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(2281851/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_2_valid : cap_relativeHlawka320Band1BoxCap560680_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_2) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_3_valid : cap_relativeHlawka320Band1BoxCap560680_3.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_3) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_4_valid : cap_relativeHlawka320Band1BoxCap560680_4.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_4) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974763175729/5000000000000:ℚ),(2280157/100000000:ℚ),(2280157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_5_valid : cap_relativeHlawka320Band1BoxCap560680_5.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_5) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(254127/20000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_6_valid : cap_relativeHlawka320Band1BoxCap560680_6.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_6) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(2281851/100000000:ℚ),(254127/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_7_valid : cap_relativeHlawka320Band1BoxCap560680_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_7) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560680_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560680_8_valid : cap_relativeHlawka320Band1BoxCap560680_8.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560680_8) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560680 : ChartReplay 128 95 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 64233241323981403546057192086206519600242627611301565428270834969346385390414533586314874762050387858755566894794626381096973860733683489239648054574254782642463633393418613279710016093584077965689985395276056208772478096000901882439828850320685590436583736447112836275882391744873008442457093293912465345329141594956427634841398717061835073385318810648860731145291270807805183830269474002509227690254994450409002444997599726356744914046925708771108340281878873201425097412514248036750720244451048780847673456712083297024422697088446091990974103795980611169996949922587632891240261261113368967250276911781013041136779149079840114590308590192707343638353793418012231246595733641178424263760712343250545986722362537267925049110336832098874380570274386026894636151449153089740501165773868313500508045125785162147513236835139112412547027958882289578186223492636649381456127146089085383247397081462995321170112935884578313366960879991834878002465742331725437372118182995996807819375305793606422426039330962829977793426678328295898166155169396042912650906713932111366884445734769338383827665063868289001387189970471859068977447668418459109769087240227084573693311055237760871659678939560296249725716259238038031792718457581391616217296785479439565827743640261266766514279390275318830812154051052143892259780148320921685521640740404395779161077227772497652562548573958860005760451678993674869565567523398944634999788519212573306255382497460173413491315912531213055593264744434864413220717555126695549421480382032469859362554884565171607368861728705592829331399326330292366545431541388419296950951844037583155905573470116621948213074114231246061162847668252770820861934075407431088226605870754799416834493123816249878026962164105035713333976615785139861982232176778006192600586620353808205170368858801026643683397787585393680912966047619233146705099405935093499116102489968067960745742800670115064730435927450647445076995145197477268664430174600583709991716839350360811956706622370572374994764048487489636916771838208746290818165250027059618750147781021489840127615397357864146956031632920903840712184619284985060173600212494204084333985057765737844036632273302645057492213028959847987437255365026637935115657991310412714319848672479556790995466978079692290433181781986699080575112404223082381294361396282600331044025767334116690684801796461060717574424556022958690773719075335303634021096651433165534221074278034880674541468925845017922040136993837259200692009715292 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560680_0,cap_relativeHlawka320Band1BoxCap560680_1,cap_relativeHlawka320Band1BoxCap560680_2,cap_relativeHlawka320Band1BoxCap560680_3,cap_relativeHlawka320Band1BoxCap560680_4,cap_relativeHlawka320Band1BoxCap560680_5,cap_relativeHlawka320Band1BoxCap560680_6,cap_relativeHlawka320Band1BoxCap560680_7,cap_relativeHlawka320Band1BoxCap560680_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560680_0 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616623872036922101625550214704174528581526156770202050503556233340680157793593418816432041087437973042908205870821165401459805883600234563084957919113015982854785999830998306993604487233531879837438666652211550042432623573044614904036749201191168 (-3560468613683650663010189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_1 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616585374672345034274207003837531559365328843745859400312916702139522354760925839897811320829257796145070839516243729605977327167209560307050036415356587675381031095856140110586872371136407483264395106329671163247036550633877611940082549920968960 (-3560430697356300208169187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_2 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3615850095846463539690946930813498667437839598172938858821703786972595634865323414188853782470849313654440012135902897614448866992036653751106720115130831171337473231953469315689060177327474425840974867843190477205443230413280617513106153801314432 (-1423882743091497426635637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_3 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3615849679095561484699962263533363836596688883676257277203340973577620568676906750610141975680281221608143040688757062915003639401974485713423175558990851714026294875456111683687059683810634317985140856265090414320241031167731590339763013191581824 (-1423882569247963502445637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_4 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616946072578073679378695855031037321118710027026719587556947833571408700552655090117572368628907294266727325250810664008674500026662304884833077467788842529228336405265770000752057220446535670954840199873940552167352258746874564900943281319391491 (-3560785748415142271519187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_5 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3615157299565659548442220623246928902788997986297668003505159617354459679582067945047209199632274341052652868962133890631827734454335946886169224581557903208581976176944799279953407110929162054328096853850445084301646179931377499875927551192936704 (-3559024776373291487744187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_6 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3615157377706453526539416605263823411985895119060441969020586681845533203715464973334127003233511537179332477549618000561068276291024378913757412708849252527156306088616837361013122451819863300502785712077790374640558538184455495138771148268974336 (-7118049759728075537215751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_7 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616541798156149310977748478671129963079175125116324439938358709596218290385646140670811284828281402744724626751799741237290667656859896465547847199396668376866263982151513960062597459798811580069346245518536967786812448078185388586056830642208896 (-142415509461793015179/34190000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_8 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616586963535159295940147159200384829915153411711624160540905842660594394090362558810435068414879009658104007075531544414950532941282854665045016404916266178182816789955308009174431583941393258482569880364517882954949023059938748160605675900186880 (-3560432209888547093894187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_9 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3615852648445737850299003163452381442612887064847269276170296466236899197723633621982630319266313632902163348007879355008334126128497147689225646236344975685379757607801096394548845410440134385170936402098267496219338683063676961799328230990147712 (-7119418594629316499510189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_10 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3614864766479347885201191963624652348518866507020214603204411471831703332255990448943758096075516312681794869119340557228223219175263867056300587744316836391270067450682238368107723223576883969485471155605738901148904639972164064656444953481785603 (-7117473564505123975310189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_11 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616878480791146475898301369582438486103916496364053387025848459372269440416119007603705332189599421702348232335932154799589918803618041965848896851524429346769126067657954149652225322398085714923485186533553836523746586166222113072536156448567552 (-7121438481016061323565751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_12 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616517861026211724831760029020230674215821570199577633970895901176212940020451844384004298348833341785048376716758210899583447549079904936183945737354850106330772161740812460182320976504099762446097014065097117774949891758131463563855142720712962 (-7120728395043906582483747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_13 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616296227687113141969562567303352299446412822067208873347039824938446785411843019588130062031915304163895453760055132043156345789121603606217004518843786708761217596120493236925745140116511977057200928659859230989159471215119661823562759559786755 (-7120292020148126089983747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_14 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616950083805505791786430626641868970250534805545654689228881859373798957894495862656486838589990273508061017731199061950036767918772443510110256047441980434142682560283261203576715206850276507130464004466617956260842698647058483525334731537330435 (-1424315879671270582985637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_15 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616623168769775250468499813654165227604718972261269789130043571227961570842224529973657120924864405318703410726423615950948999305593922864613591502599973089974692566170407680212744980115462633130946663138791275857276420042711104701562397409751296 (-3560467866333788022565281/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_16 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616383537001093671237846823649295461728405377576324845493324505183503050615588626266799705144782218492638246520475054039226272703690966865586366032764588103416504409304349514708896300321906277043717257579349024300589603859953064977430031439573250 (-178011604044005529717603/42737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560680_17 : ReplayLeaf 95 9 := (decodeReplayLeaf 16 3616695084347310637066032918105503116610273964754741511330721188363880954690322843704327800526108603955583527485274250806748858911146354369624991267071700524174410245143776635468263178284816666777490984158153521225898017140161966320038312824209538 (-356053867642791322750047/85475000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560680 : ChartTree 95 9 :=
  .split 0 true
    (.split 2 false
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_3)))
          (.leaf leaf_relativeHlawka320Band1BoxCap560680_4))
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_6))
          (.leaf leaf_relativeHlawka320Band1BoxCap560680_7)))
      (.split 1 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_9))
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_10))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560680_12))
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_13)))
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560680_14)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_15)
            (.leaf leaf_relativeHlawka320Band1BoxCap560680_16)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560680_17)

private def supportIndex_relativeHlawka320Band1BoxCap560680 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560680_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560680.support (supportIndex_relativeHlawka320Band1BoxCap560680 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560680_through95 : ∀ j : Fin 31, ((model_relativeHlawka320Band1BoxCap560680.support (supportIndex_relativeHlawka320Band1BoxCap560680 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560680 : ∀ j, ((model_relativeHlawka320Band1BoxCap560680.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560680 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560680_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560680 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560680_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560680_0_valid : leaf_relativeHlawka320Band1BoxCap560680_0.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560680_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_1_valid : leaf_relativeHlawka320Band1BoxCap560680_1.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560680_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_2_valid : leaf_relativeHlawka320Band1BoxCap560680_2.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560680_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_3_valid : leaf_relativeHlawka320Band1BoxCap560680_3.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560680_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_4_valid : leaf_relativeHlawka320Band1BoxCap560680_4.Valid model_relativeHlawka320Band1BoxCap560680 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560680_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_5_valid : leaf_relativeHlawka320Band1BoxCap560680_5.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560680_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_6_valid : leaf_relativeHlawka320Band1BoxCap560680_6.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560680_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_7_valid : leaf_relativeHlawka320Band1BoxCap560680_7.Valid model_relativeHlawka320Band1BoxCap560680 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560680_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_8_valid : leaf_relativeHlawka320Band1BoxCap560680_8.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560680_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_9_valid : leaf_relativeHlawka320Band1BoxCap560680_9.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560680_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_10_valid : leaf_relativeHlawka320Band1BoxCap560680_10.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560680_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_11_valid : leaf_relativeHlawka320Band1BoxCap560680_11.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560680_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_12_valid : leaf_relativeHlawka320Band1BoxCap560680_12.Valid model_relativeHlawka320Band1BoxCap560680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560680_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_13_valid : leaf_relativeHlawka320Band1BoxCap560680_13.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560680_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_14_valid : leaf_relativeHlawka320Band1BoxCap560680_14.Valid model_relativeHlawka320Band1BoxCap560680 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560680_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_15_valid : leaf_relativeHlawka320Band1BoxCap560680_15.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560680_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_16_valid : leaf_relativeHlawka320Band1BoxCap560680_16.Valid model_relativeHlawka320Band1BoxCap560680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560680_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560680_17_valid : leaf_relativeHlawka320Band1BoxCap560680_17.Valid model_relativeHlawka320Band1BoxCap560680 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560680) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560680_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560680 : tree_relativeHlawka320Band1BoxCap560680.Valid model_relativeHlawka320Band1BoxCap560680 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560680_0_valid,leaf_relativeHlawka320Band1BoxCap560680_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560680_2_valid,leaf_relativeHlawka320Band1BoxCap560680_3_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560680_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560680_5_valid,leaf_relativeHlawka320Band1BoxCap560680_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560680_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560680_8_valid,leaf_relativeHlawka320Band1BoxCap560680_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560680_10_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560680_11_valid,leaf_relativeHlawka320Band1BoxCap560680_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560680_13_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560680_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560680_15_valid,leaf_relativeHlawka320Band1BoxCap560680_16_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560680_17_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560680 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560680.orders model_relativeHlawka320Band1BoxCap560680.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560680,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560680.orders model_relativeHlawka320Band1BoxCap560680.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560680.orders model_relativeHlawka320Band1BoxCap560680.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560680.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560680_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560680.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560680.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560680,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560680.signs i (model_relativeHlawka320Band1BoxCap560680.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560680 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560680,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560680 valid_relativeHlawka320Band1BoxCap560680
private def model_relativeHlawka320Band1BoxCap560681 : ChartReplay 128 133 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 83498119151125359087358203150303292145919268797562517534326840457419457182397135733798806295622134474112003077354862525835506124689448552500270998496218935085787624842528842640142627593522394606895203307938833153998393594123002308828094601826032379695103531057934731129455972351235068530430548543127467414890633588138070999171271893813425864002726125365365576444457066257190331273762570389241449563390138449006251473315561693694843156959562792401178976633304984754828101374393347607346479798142916767852523362581734187424452736362851182423061289832227571004405167699798974085144019055474930338863198136819140727599400828505960819425633098953059255767925747882459041829414765158389478884683024695150556066206323251896653100953503620130524228920371416325078840242661738471383715037941906846521247428465016896836330180582914843143498352613300474653059036001287195377492342063345209416569731244892195714763970335441691585228649867240386186536423235060821899928156662169048871121557574745077849309921860426305275119834961611372336378486557958522503507182483323125599102827671754212391641266859447922623506091506285057195271389624184777026072717975649127559586448364127716382971409093007012192253633634845542766337710700521860360793944799167571633823868641648219997034131753522460013104054928854027934935750513304840031227539668608390433547924122383141919721546106556998937298298751024697375738558440076858149298248818346277710406025900731944773964021842503708774021288258765006650537825455807096682702371518032695520327757954539256842963753643448952863751979429328661084783256156967549309294364154179500607660800606799617066304486971060316196244001251989427207516789826531954371895529259766951033077880608016503414482790322775030367921575831722258269171511954642018770235095740356007723644271644507687761622405730238112237000798812349132472203717556388110690228503165985560025413108610659118064329313402018676142134240992738529834235262669479991560680686050911639969105929251465280784607038512912539941149409194764355491951929152643370324339375156439681839875520842619714741181010458345075710941754588025330467708102709718375341437215790687896534656468861932270987169567407951930945862017140698995674811567883734662972559523558440786700192310836980465714886028857070855964922108011283387047082230547177045223337842829152223799685117231808857598745900063442172398623556732202159544365509269080753909912598036627436244652905867704505936921082779781256996254179865622022355601134966374109815632097015681812106238034385141691613311216684154063478850464738049275145148240038038425849767358722434708417646005967430170940620201697215392240083864976727517839190732041618597377970596622288322310189851218950009131032934897767022561571186301530472155520012586897814347566919893142410125398552144300092787307444598145015392273560875022257896654997236853441269684809331565537681414266712492998974408630292787329979234357372990771943977381532264441706305142926554831969831013611855412836396030024705316970092044645631395657221177042801384274150284956842802570372749637625465360431145922783887406051880177379857781026680513811830847326963081923556828144510440171393553361678813571650291302736179347183570106140925416646435240775313572597537348412628963817550837000937644455623684658510524813241823799626478398864179294203977324423312011638016272648865866101526719768577069094614720881154635278504568402766877640391381907659750737135628288108249475793696377410640 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560680_0,cap_relativeHlawka320Band1BoxCap560680_1,cap_relativeHlawka320Band1BoxCap560680_2,cap_relativeHlawka320Band1BoxCap560680_4,cap_relativeHlawka320Band1BoxCap560680_6,cap_relativeHlawka320Band1BoxCap560680_3,cap_relativeHlawka320Band1BoxCap560680_5,cap_relativeHlawka320Band1BoxCap560680_7,cap_relativeHlawka320Band1BoxCap560680_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560681_0 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616148437398471605215552178837176188772401010246508722712939545393194231275726043910013215287032846294402314559715674047345624490564047795879340310200351878076091839163875825221441430976649494828169245751093462203548799974730444328686550461264128 (-3560000471813731787910189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_1 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616083893102515923901305220876415951378440346412618338963095148636509052727816304411064689278817489415441222393369356698442732622559038618253134639063909005342713269191818254552621722107243242292776690762307902787188823134136224392266006656618625 (-1423974780456516916265637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_2 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615797663373598521627383731813277203313198812716375535233613854749454053343245677210285936991683618124862139937923419639294082565254938877930409433955249339991725933895291608187484144521053171814039053572578221853421238171611358318592547899912448 (-3559655237898386632019187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_3 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615772475990955279599817240685869997464510120728598382990340364769663949810668571608561335310148178007433841248105882590673518069100852958290545908880588463421885741268758703244581771800075432440408799515791049654394170619220002809258039160864897 (-1423852190069071647275637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_4 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615679983337630666884333240958471903338694621070101585098411834441041592892844453350845052361952721809015893766010292533279581891957550959363185257750774308342351091157819749054386776453559982113197870470090431250820755203160726794612390052434049 (-3559539329446637702894187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_5 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615297822760446160811882056704589339008577835987470786650729107863609141968796285562892107543981807290934389853646593342223231144946875722593446358934073425801974276854448047172421273548892986372061545075401979484547752346743022544821300677972097 (-1423665250276684747385637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_6 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615481896424497931172103578205946062628753445830988063800765040284536958689576735947489416529017960780123432512024428402148586736502924333216350979724770774165589195772424946936558422224015348386308451437651409602355773153929016331325054988206211 (-7118688794176506114440751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_7 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615481557814389406667719207964667029578716699382615232776124411720651002029405927329807076120832725394374098663259106583288094345400999677250793004091631219487791285829488203014250465260570711899296869777165120154754595232260474445435853152473217 (-1779672022124705872829499/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_8 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615151334818374211994342665618876343513658654769820044572601367192636805908438700419902987393606773299828753933359071433228802851646905078034699349587975578387778150355616320938903819932943480891328940484399651568585707390154551782032495444476033 (-7118037793682382814908747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_9 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615150944114403535440294540043748946100819799942090959439323347707942351092633747608937415619811429589695360350561801115793043450524433820709203395581110767710557107008104228260140739366688030281258038518043714365582279844993913229130566830272641 (-3559018562463200071508277/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_10 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616099625449068279555143018979497527037103986634069825661204366998751707484594942035087896262533292427669104261516552007673273361341804552267136843061920484031654346172185778407059085412948708991873968292416441228301901434004956039350317931507843 (-1423980973401684532745637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_11 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615878070250763204004322017001546087666062780568681432161724405140788764646131971298898420692391575370841035643606057030380818615488385149694096115594866830565483365637261182095818559129245501628688563669886488151188700602285529236650259250229506 (-7119468670139080199546181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_12 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615394118265752398259148196290250272428426925413446639949397560596197373968510854809046064826758659288517895358202694815043102175314374287239333421033189759109396092341290139843905057730047769831190176146169429607022857774696940696035814150475907 (-1423703169301487823815637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_13 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616305318066164056885267721477969544423199758114466646222724374504610961460906920748815587206926597562656948172284879708012733562827086602144643874567440618559099860696552732597367817621822455688956343909744357713988923705317125465553541171065094 (-3560155002690943289552781/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_14 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616163440430945985575757266362744003097469527464469489583246068187338353921092533749094086284570524169070498077221522378821273285484529186253340308799308570072753909469621423446513623642888053972995121913723735846796342284767660458327680235942150 (-7120030591236057747810189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_15 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616178313228762511902366471708830497566215802794622223775097396364919659249489830015047989847259456774405383571518526610781324998073549570191754606955819582172955767006306798589766770939886437103128287733861477678687757044594332684362385903923462 (-7120059866271344151183747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_16 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615502916298120098684669255668127929251488027654697731945920734588368618820628417120291085705656625212592212832359637169666474038906678188811316959715794009518580180739243311404442370869038230773364389651227098943018464837916043888753459356192896 (-142374600045602987079/34190000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_17 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3615304152164770970156058242900842832369058396585315707566544032839553552337997434901500109985364054529595734071583892379301296850535714363823432009816322088142669520023714022469602703683818439157970465456599283772291002581946519307763418121330819 (-3559169358765555582008277/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_18 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616333344564327146547817238647119021406017502148165068133252121506946021360759087680288194676556280094402518858577907306434076365303847849197029355785578969032992788071350136328240986276936065792143332813991757692721220650616069004264583311995142 (-7120365163041785078085189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_19 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616155834726982994048829159463370039148877012699256207311058176471467574803339811898130568363217930178453684041206599224535465182533175736872816569105877493219495696210587296196755797499331034073761708652951175552455386416641280762312496376787206 (-3560007796966685710186779/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560681_20 : ReplayLeaf 133 9 := (decodeReplayLeaf 16 3616289481531885720583800117125066259693079186756595320580537340216511029430531970521232474917677646504995049551025217087700329836318028465430126535037832789520429428661112665861193912784178894012501555645846170377229191096459588040690264810008840 (-356013938079331279480047/85475000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560681 : ChartTree 133 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_9))))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_11))
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_12))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_13)
              (.leaf leaf_relativeHlawka320Band1BoxCap560681_14))
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_16)
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_18)
            (.leaf leaf_relativeHlawka320Band1BoxCap560681_19)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560681_20)

private def supportIndex_relativeHlawka320Band1BoxCap560681 {n : ℕ} (start : ℕ) (h : start+n≤133)
    (j : Fin n) : Fin 133 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560681_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560681.support (supportIndex_relativeHlawka320Band1BoxCap560681 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560681_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560681.support (supportIndex_relativeHlawka320Band1BoxCap560681 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560681_through133 : ∀ j : Fin 5, ((model_relativeHlawka320Band1BoxCap560681.support (supportIndex_relativeHlawka320Band1BoxCap560681 128 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560681 : ∀ j, ((model_relativeHlawka320Band1BoxCap560681.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560681 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560681_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560681 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560681_through128 a
    rwa [hEq] at hValid
  by_cases ht133 : j.val<133
  · let a : Fin 5 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560681 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560681_through133 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560681_0_valid : leaf_relativeHlawka320Band1BoxCap560681_0.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560681_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_1_valid : leaf_relativeHlawka320Band1BoxCap560681_1.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560681_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_2_valid : leaf_relativeHlawka320Band1BoxCap560681_2.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560681_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_3_valid : leaf_relativeHlawka320Band1BoxCap560681_3.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560681_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_4_valid : leaf_relativeHlawka320Band1BoxCap560681_4.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560681_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_5_valid : leaf_relativeHlawka320Band1BoxCap560681_5.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560681_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_6_valid : leaf_relativeHlawka320Band1BoxCap560681_6.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560681_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_7_valid : leaf_relativeHlawka320Band1BoxCap560681_7.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560681_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_8_valid : leaf_relativeHlawka320Band1BoxCap560681_8.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560681_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_9_valid : leaf_relativeHlawka320Band1BoxCap560681_9.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560681_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_10_valid : leaf_relativeHlawka320Band1BoxCap560681_10.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560681_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_11_valid : leaf_relativeHlawka320Band1BoxCap560681_11.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560681_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_12_valid : leaf_relativeHlawka320Band1BoxCap560681_12.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560681_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_13_valid : leaf_relativeHlawka320Band1BoxCap560681_13.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560681_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_14_valid : leaf_relativeHlawka320Band1BoxCap560681_14.Valid model_relativeHlawka320Band1BoxCap560681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560681_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_15_valid : leaf_relativeHlawka320Band1BoxCap560681_15.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560681_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_16_valid : leaf_relativeHlawka320Band1BoxCap560681_16.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560681_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_17_valid : leaf_relativeHlawka320Band1BoxCap560681_17.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560681_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_18_valid : leaf_relativeHlawka320Band1BoxCap560681_18.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560681_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_19_valid : leaf_relativeHlawka320Band1BoxCap560681_19.Valid model_relativeHlawka320Band1BoxCap560681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560681_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560681_20_valid : leaf_relativeHlawka320Band1BoxCap560681_20.Valid model_relativeHlawka320Band1BoxCap560681 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560681) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560681_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560681 : tree_relativeHlawka320Band1BoxCap560681.Valid model_relativeHlawka320Band1BoxCap560681 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560681_0_valid,leaf_relativeHlawka320Band1BoxCap560681_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560681_2_valid,leaf_relativeHlawka320Band1BoxCap560681_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560681_4_valid,leaf_relativeHlawka320Band1BoxCap560681_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560681_6_valid,leaf_relativeHlawka320Band1BoxCap560681_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560681_8_valid,leaf_relativeHlawka320Band1BoxCap560681_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560681_10_valid,leaf_relativeHlawka320Band1BoxCap560681_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560681_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560681_13_valid,leaf_relativeHlawka320Band1BoxCap560681_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560681_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560681_16_valid,leaf_relativeHlawka320Band1BoxCap560681_17_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560681_18_valid,leaf_relativeHlawka320Band1BoxCap560681_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560681_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560681 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560681.orders model_relativeHlawka320Band1BoxCap560681.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560681,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560681.orders model_relativeHlawka320Band1BoxCap560681.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560681.orders model_relativeHlawka320Band1BoxCap560681.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560681.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560680_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560680_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560681.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560681.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560681,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560681.signs i (model_relativeHlawka320Band1BoxCap560681.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560681 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560681,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560681 valid_relativeHlawka320Band1BoxCap560681
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (263/80 : ℝ)≤p) (hb : p≤(33/10 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560680 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560681 p ha hb X h he ht

#print axioms solution
