-- Prove2me | solution 1 for Hlawka330.b3r31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:19:15.372522+00:00
-- url     : https://prove2.me/submissions/d5863814-ba35-405f-a7a8-15d22907f501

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

def gridExponentsRelative139d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109863511595, 10109863511598), (10220071668478, 10220071668481), (10330622888198, 10330622888201),
  (10441515607618, 10441515607621), (10552748282526, 10552748282529), (10664319387272, 10664319387275), (10776227414403, 10776227414406),
  (10888470874314, 10888470874317), (11001048294908, 11001048294911), (11113958221262, 11113958221265), (11227199215305, 11227199215308),
  (11340769855502, 11340769855505), (11454668736545, 11454668736548), (11568894469059, 11568894469062), (11683445679304, 11683445679307),
  (11798321008895, 11798321008898), (11913519114524, 11913519114527), (12029038667690, 12029038667693), (12144878354431, 12144878354434),
  (12261036875076, 12261036875079), (12377512943984, 12377512943987), (12494305289305, 12494305289308), (12611412652740, 12611412652743),
  (12728833789309, 12728833789312), (12846567467118, 12846567467121), (12964612467143, 12964612467146), (13082967583010, 13082967583013),
  (13201631620781, 13201631620784), (13320603398752, 13320603398755), (13439881747243, 13439881747246), (13559465508409, 13559465508412),
  (13679353536037, 13679353536040), (13799544695366, 13799544695369), (13920037862895, 13920037862898), (14040831926207, 14040831926210),
  (14161925783791, 14161925783794), (14283318344867, 14283318344870), (14405008529221, 14405008529224), (14526995267034, 14526995267037),
  (14649277498726, 14649277498729), (14771854174795, 14771854174798), (14894724255660, 14894724255663), (15017886711515, 15017886711518),
  (15141340522173, 15141340522176), (15265084676927, 15265084676930), (15389118174404, 15389118174407), (15513440022426, 15513440022429),
  (15638049237876, 15638049237879), (15762944846560, 15762944846563), (15888125883080, 15888125883083), (16013591390702, 16013591390705),
  (16139340421235, 16139340421238), (16265372034901, 16265372034904), (16391685300220, 16391685300223), (16518279293889, 16518279293892),
  (16645153100666, 16645153100669), (16772305813257, 16772305813260), (16899736532204, 16899736532207), (17027444365772, 17027444365775),
  (17155428429850, 17155428429853), (17283687847837, 17283687847840), (17412221750543, 17412221750546), (17541029276087, 17541029276090),
  (17670109569798, 17670109569801), (17799461784116, 17799461784119), (17929085078498, 17929085078501), (18058978619322, 18058978619325),
  (18189141579796, 18189141579799), (18319573139869, 18319573139872), (18450272486139, 18450272486142), (18581238811767, 18581238811770),
  (18712471316391, 18712471316394), (18843969206045, 18843969206048), (18975731693069, 18975731693072), (19107757996038, 19107757996041),
  (19240047339671, 19240047339674), (19372598954762, 19372598954765), (19505412078100, 19505412078103), (19638485952389, 19638485952392),
  (19771819826181, 19771819826184), (19905412953797, 19905412953800), (20039264595261, 20039264595264), (20173374016222, 20173374016225),
  (20307740487892, 20307740487895), (20442363286973, 20442363286976), (20577241695592, 20577241695595), (20712375001236, 20712375001239),
  (20847762496685, 20847762496688), (20983403479949, 20983403479952), (21119297254207, 21119297254210), (21255443127744, 21255443127747),
  (21391840413889, 21391840413892), (21528488430958, 21528488430961), (21665386502196, 21665386502199), (21802533955714, 21802533955717),
  (21939930124439, 21939930124442), (22077574346055, 22077574346058), (22215465962947, 22215465962950), (22353604322147, 22353604322150),
  (22491988775286, 22491988775289), (22630618678533, 22630618678536), (22769493392551, 22769493392554), (22908612282441, 22908612282444),
  (23047974717697, 23047974717700), (23187580072153, 23187580072156), (23327427723934, 23327427723937), (23467517055413, 23467517055416),
  (23607847453160, 23607847453163), (23748418307895, 23748418307898), (23889229014447, 23889229014450), (24030278971707, 24030278971710),
  (24171567582581, 24171567582584), (24313094253950, 24313094253953), (24454858396627, 24454858396630), (24596859425312, 24596859425315),
  (24739096758555, 24739096758558), (24881569818709, 24881569818712), (25024278031897, 25024278031900), (25167220827964, 25167220827967),
  (25310397640446, 25310397640449), (25453807906523, 25453807906526), (25597451066990, 25597451066993), (25741326566212, 25741326566215),
  (25885433852089, 25885433852092), (26029772376024, 26029772376027), (26174341592879, 26174341592882), (26319140960948, 26319140960951),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative139d40n128[i.val]!⟩

theorem supportGridValidRelative139d40n128 : supportGridRelative139d40n128.Valid (139/99:ℚ) (139/99:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0310_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_0_valid : cap_relativeHlawka330Band3Box0310_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_1_valid : cap_relativeHlawka330Band3Box0310_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_2_valid : cap_relativeHlawka330Band3Box0310_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_2) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_3_valid : cap_relativeHlawka330Band3Box0310_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_4_valid : cap_relativeHlawka330Band3Box0310_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_5_valid : cap_relativeHlawka330Band3Box0310_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_5) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_6_valid : cap_relativeHlawka330Band3Box0310_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_6) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_7_valid : cap_relativeHlawka330Band3Box0310_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_7) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0310_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0310_8_valid : cap_relativeHlawka330Band3Box0310_8.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0310_8) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0310 : ChartReplay 128 65 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 155480696544676604736463165684219731747490291240748268727117927019909491617045653140125257963890747976492703922732551229193158172722029886343190359065100543704644520188315356103792004491623285142660644602195080957309212512643739182705073027721503359545520761022641331742109907172335329222748276906569502487894400880431679418956492011549623698585055129190731845111149430546313339380341795328505478461075121955833482520272208270621597758274587285733715633235723316705626866234753132048807915266943415419107532680068135791819234279153234772762195209263943007221769493786248403140384974015987578011501588892582846807419165707709060306765443225106166946632715011935081072460136510535281552679418386600311617667512786732802476943132324581747820788400848220007892990810259724879446994892117029585957965852712031687023686873923192774661928023804405473444458968960524297631421974985159088382260223546061836347703447070690173313976455051364913035560897377617983273419212482143013963890140807475078139499012432392902698016247753035328064956649107177980276014660359738528568638238417344095569178691859997076476660305831585816710744250038555316248834988604134281255514367304615601645530135589036418456379197968536204022221842929476137053982076501950459565300263935201287600706421214020315509426241797133064300927761175104552109076951446045279368762598508358080187458182377185812012765903867639187705933776355410371040082375601948766755040477591590396800095255293736401435915395901336590095440211338876131229066314485421118051238374333000627080870605563967883078932013312623775859208279168675855156887568400920446835608566104627510631617967673043383791413515529062237915148838541172577056010917876 j.val
  caps := ![cap_relativeHlawka330Band3Box0310_0,cap_relativeHlawka330Band3Box0310_1,cap_relativeHlawka330Band3Box0310_2,cap_relativeHlawka330Band3Box0310_3,cap_relativeHlawka330Band3Box0310_4,cap_relativeHlawka330Band3Box0310_5,cap_relativeHlawka330Band3Box0310_6,cap_relativeHlawka330Band3Box0310_7,cap_relativeHlawka330Band3Box0310_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0310_0 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952801066331199459044987266190645372151211462722879474224871119958203570241147225147516551793964512438272022554125778250078790835601552245297207113096649718582804302004987578394274347908540859188274255679978577696462101380673061405858023770538240 (-3625661653266369149413413/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_1 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952853160193956488423544291991189862091039320570783194532821641463926724410015481371793998472401079531631768625231404478334502182749004738485457016470450099943932942409587908268678383793480213030784985715627091027992303756066928653473200294445314 (-3625709508182826563124207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_2 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952018408137140040284339178124835789457874506652603631380202786541517234680726560113817106638729874537896383515209832654349587052687106523511211959400866574933045865897219988286538974882737315468312830993433555038514005434162329428073218906374403 (-1812471916298178663873221/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_3 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3953696611925852746416641955272660565200889282822110713854590490769251780010752937526628744629920389330882645659344296916588312736750072347088939214965434726402969479075292097965585107120017082053994017700047020865512282486258786077068294233899267 (-3626483163363834957361707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_4 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3953826898676607686066261392204252335642290826935772295008109059146276759491886665234566090398773780169894868471068903005433240088335855040903082702456985535744955068819112180393183738533663891501153300068668550627238182023363860089954427107655939 (-3626602661805427672299207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_5 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3953723231889721637719002673569621891984422034070394293943019263312870277331263328234078807701230567348585830640783410267430704488495082137119897628519785253007176797559945707069319194745387007433126657438891292296180701794538212085005485722943747 (-3626507576278306872052821/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_6 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952578286927119517099173687738602125975622367408200865018473947984958045792615909159628773533776137767560577070077874332308388177649893713207332992698056096683785784295365743401682024582495864139982955131440233399066811936867307404940869284512003 (-906364340059131867901809/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_7 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952228372450981893768905317629022839685122399323561673138688790195260121043914676057876548355248104885778152096276393489353320712142052084716288999975348904246203222343048235903507236294905640885296224080548532974906022584536622310862755803545859 (-362513641127101598213053/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_8 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952758036800562076022339586935988177181265727438802208448085700603016742766306961128172482021535408286682978098858487392601435178633097274986263556003752594942997345006960905155138801887916922664033746725656598663740776317932982530968110215315712 (-906405565790563656895559/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_9 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3952641112125604540269030822659484597617045283623473584697188341601939100392036150489777311518357708459959418368836933035148080768880121972693100996876527150627325361604227813810977800771523720928901395209409638498291884581776707332872522554786050 (-3625515026583411245361909/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0310_10 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3950621693535834167443104804947750424272715645484093010365600641391856200373326600759581676125307371134538794883665917106008991077926210679727059123652336317109449990075109634873907356306795950589308994841586554052434728050025385333052147952763010 (-724732543676508015530553/159275000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0310 : ChartTree 65 9 :=
  .split 0 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0310_0)
            (.leaf leaf_relativeHlawka330Band3Box0310_1))
          (.leaf leaf_relativeHlawka330Band3Box0310_2))
        (.leaf leaf_relativeHlawka330Band3Box0310_3))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0310_4)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0310_5)
            (.leaf leaf_relativeHlawka330Band3Box0310_6)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0310_7)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0310_8)
            (.leaf leaf_relativeHlawka330Band3Box0310_9)))))
    (.leaf leaf_relativeHlawka330Band3Box0310_10)

private def supportIndex_relativeHlawka330Band3Box0310 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0310_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0310.support (supportIndex_relativeHlawka330Band3Box0310 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0310_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0310.support (supportIndex_relativeHlawka330Band3Box0310 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0310 : ∀ j, ((model_relativeHlawka330Band3Box0310.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0310 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0310_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0310 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0310_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0310_0_valid : leaf_relativeHlawka330Band3Box0310_0.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0310_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_1_valid : leaf_relativeHlawka330Band3Box0310_1.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0310_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_2_valid : leaf_relativeHlawka330Band3Box0310_2.Valid model_relativeHlawka330Band3Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0310_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_3_valid : leaf_relativeHlawka330Band3Box0310_3.Valid model_relativeHlawka330Band3Box0310 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0310_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_4_valid : leaf_relativeHlawka330Band3Box0310_4.Valid model_relativeHlawka330Band3Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0310_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_5_valid : leaf_relativeHlawka330Band3Box0310_5.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0310_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_6_valid : leaf_relativeHlawka330Band3Box0310_6.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0310_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_7_valid : leaf_relativeHlawka330Band3Box0310_7.Valid model_relativeHlawka330Band3Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0310_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_8_valid : leaf_relativeHlawka330Band3Box0310_8.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0310_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_9_valid : leaf_relativeHlawka330Band3Box0310_9.Valid model_relativeHlawka330Band3Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0310_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0310_10_valid : leaf_relativeHlawka330Band3Box0310_10.Valid model_relativeHlawka330Band3Box0310 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0310) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka330Band3Box0310_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0310 : tree_relativeHlawka330Band3Box0310.Valid model_relativeHlawka330Band3Box0310 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0310_0_valid,leaf_relativeHlawka330Band3Box0310_1_valid⟩,leaf_relativeHlawka330Band3Box0310_2_valid⟩,leaf_relativeHlawka330Band3Box0310_3_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0310_4_valid,⟨leaf_relativeHlawka330Band3Box0310_5_valid,leaf_relativeHlawka330Band3Box0310_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0310_7_valid,⟨leaf_relativeHlawka330Band3Box0310_8_valid,leaf_relativeHlawka330Band3Box0310_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0310_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0310 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0310.orders model_relativeHlawka330Band3Box0310.signs := by
    simpa only [model_relativeHlawka330Band3Box0310,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0310.orders model_relativeHlawka330Band3Box0310.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0310.orders model_relativeHlawka330Band3Box0310.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0310.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0310_0_valid
    · exact cap_relativeHlawka330Band3Box0310_1_valid
    · exact cap_relativeHlawka330Band3Box0310_2_valid
    · exact cap_relativeHlawka330Band3Box0310_3_valid
    · exact cap_relativeHlawka330Band3Box0310_4_valid
    · exact cap_relativeHlawka330Band3Box0310_5_valid
    · exact cap_relativeHlawka330Band3Box0310_6_valid
    · exact cap_relativeHlawka330Band3Box0310_7_valid
    · exact cap_relativeHlawka330Band3Box0310_8_valid
  have hExtra : model_relativeHlawka330Band3Box0310.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0310.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0310,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0310.signs i (model_relativeHlawka330Band3Box0310.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0310 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0310,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0310 valid_relativeHlawka330Band3Box0310
private def cap_relativeHlawka330Band3Box0311_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(31277/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0311_7_valid : cap_relativeHlawka330Band3Box0311_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0311_7) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0311_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9987167410447/10000000000000:ℚ),(132247/12500000:ℚ),(156709/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0311_8_valid : cap_relativeHlawka330Band3Box0311_8.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0311_8) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0311_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9962220413639/10000000000000:ℚ),(597163/25000000:ℚ),(312909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0311_9_valid : cap_relativeHlawka330Band3Box0311_9.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0311_9) (p:=(277/80:ℚ)) (caps:=![⟨(7598133383/2500000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0311 : ChartReplay 128 129 11 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 1162069490968759806108367950678267688492514050379669582606484564273090230425809556857759861729866906434655312932699950558061716948149948648679061251056844286532668498462162481426873120599053361614101525207983158229589703847316135262636270606595510760355651550213247616758655225433127940988559937926804168590751990158850192559495285578946449389467812671543699840489257347582502763326417910873034992942127529571606700425355596645494712884179210583658433525395658770027192524360566771155579729153752686867846253898454214559733401661877130088879967867251509366485459598591011277734172938077958219430866456285755287911205744097687209843806842357624669687679344135185502858642854286424302537801700419558236301306281716842942732761251893267060709033124469152962196252367240341320644690359229636619617387392179065946322256522161323274405867285084480756119721953976704244627844795259608371002838271983172235440410050633743703283473513782285786468188395288531411849282481710349810401970731408677893001568759922879585612830094765283691647670191463402434545821355631196504569781178103841304315704850278155255661432676264726680584098266353069681420125294424809832940219728375535247029182372110120678447445100161300020238796377440668116980458870169504905405483092695254146582669646537282747476574581733271164431774612488319043022577135501863997990962139260816011594576056512926724457463726117721221309128664952159571757723086528879004354929351854095425321107305060283231033144217990471248720396712242963238504827361945260700925960593791834953053897612494735559046620385761392842651074301014010934559734893523521892645875825585350441834995638463119684811298850109013619517571936355294089556897780431503826185844755914130856405805463501901061192509029549991061494029080885356156622069822266317756257432249260380856588960342947007360459386727931933262291133702137317115940800083366455002837813545595668279969726054300612512951386923747382461570324645154449319370899017762703075055683077945081414989241339529654820994589269832029959877035898785440911760173175725724060256601242871230145931589518723041915391828962742108123113854329134354428004806611881043401098660476632404390675344143143585166271078336456926846844148737221108275757491575939211978024360763229158527315711542310372594531129681912900830868661010353302884611899346179612310899093568471409536510178009445735913963810163594631815385003274304737693662497665921086632294916690348915015577051309253419510903104465182792898033883407645594146467164230385182428429958617900993909649724747319389701534444952436401082485029315771550005927545050736129061035394983072291448171793074169469821067144260500995797210805372715703485623467935697700549718236402490025736337412177284977609350627319034576282696795153404595724596817215504465819589195290803872752644023788323565492206224803475056571222389563317709052099864381912532456351305391756095471579627453893382109442816324252055325392209042837090018647483699843198552592420610741154826082510058096465593984834489747669383501975046411750135744384358052236134530620842123575152792782620464633200715664777625214991399752252733813879987411477142188010209280729616440911602387068956965776509295566437447225451527711836231902336707732007129480308540207150842213637088826132135097998082882098525949453599097693886093149161842863675032287292031552876095823295164384 j.val
  caps := ![cap_relativeHlawka330Band3Box0310_0,cap_relativeHlawka330Band3Box0310_1,cap_relativeHlawka330Band3Box0310_2,cap_relativeHlawka330Band3Box0310_3,cap_relativeHlawka330Band3Box0310_4,cap_relativeHlawka330Band3Box0310_7,cap_relativeHlawka330Band3Box0310_5,cap_relativeHlawka330Band3Box0311_7,cap_relativeHlawka330Band3Box0311_8,cap_relativeHlawka330Band3Box0311_9,cap_relativeHlawka330Band3Box0310_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0311_0 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953151553839827543318387993957905194199599879157580228742015982044497432224153447083452331790731405306322869739725056435076482924358500737001291819182239730980887564463240546653728751394553485416861841338284680523077545406904093616798052731437312 (-1812991620400344852548221/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_1 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952586048912670856822280198048145761054578598887260670693285332617509931910432181598441342168476869307362660225225256904276987579800769596391176727190464841152023253054839113236658497963466585150831417518125445140306503904303434683448864029655298 (-226591531359801514168421/49773437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_2 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3951761090502053187183977865351603854745901756579654492414836492006949896971880190414478673039477184435747596924828930945349321899007061181461343303290911437647814626083938916788269853624087807741966457895392844560427789569616708269449904977985795 (-3624707806664924517324207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_3 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3937496983424347975498794527901254304596732694648241433556777495908482060131748238277743208275318525361162701270568839212259312571430576683115150111555509578874093417709220012178550574638955815729001773857277983024684255683866865515485436289491074 (-722324853362588071775553/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_4 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953437132395461468739626957533035372049825678254085629154629993830617421814743920724299807086962616166877037742644671820853719517907296436907554604997948768622470783455359833332086882157100691966971137478217403473288039731185285159425839217623299 (-3626245178885867311561707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_5 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3937260607522088615999834090403493359327081509682671610486990547943631217977372183562026915235941948048673657274082018193732625854958351388819479953835592585234511981681034247534126670876847633276736947221027700347482360218364773473240144999133314 (-3611407422818597467985001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_6 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953577863965698392632240195140577886226206769516267941399835014735553141791818714322234353711947317621639350525099291528807667113010492769119032390288102069248343238461817247473243330106872574886306878280618622858131474743612660274453004591677696 (-906593562284381979414309/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_7 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953816818514164090440128857099849829458566363284237803368895151785009286747554829089754474057309667030967613238546860896429553669166038449682169695081241755602347189504988054391385205919928071057834284778700237348732800699827573016655134185865472 (-3626593408396121779304471/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_8 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952414894526582844196109210691842550544912856969290612846359493041641373152513773346321608529639163881032104596030655386891326228759365673214888181182275624641604173032566417937631843858682607731413320874343134039048496743233426023796086426681600 (-906326881053618422234861/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_9 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953625946601022979450418384310193226973013255749418330452866132907606144352819655734384997786553565040538682850085483941317436281606552004907233561947788821980330635029147445149926606097702041805232455616927937464169229477507534817039137311932672 (-3626418329046397809185001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_10 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952972845843640195543459139404929845632849294226507418877692561771913086599450913253517512046074811883164229303172088715501715179252452163784876972332740077018371295371752143024042482182592394710310616605043435158099631353702090073958669315137664 (-3625819312688748770660001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_11 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952229388281305233721158208303971226103913626960099987630067982494993731821712333771914143591825157824849250026832217956434195223597769526651485877876469017691634087475165891454066402057931380545769482524417466909008057397690993827118955291746432 (-362513735891220381949303/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_12 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953571560608304963787228917241304107104201518900339466727193988937499043713154651003886126356368359181917509764313686848225516796851493762707928967112231145158185791651093194923068333384634448710896199809653332272423398643047794417900675238838528 (-72527368770609946524467/15927500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_13 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952941355103603919107971605446511201435907788491820760364037408624320856500645290659777989806254575090276473599983304398562958476537793898931081586744075246864359421623768755503259188265738399346775415602735887848411643486493755724191497762488576 (-725158068915039288050223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_14 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952857692360016328509363133747036415236102959991304286619698413033123125697207916311878123082165686243945739194076738779076802919185767765008968668474509952463196644741278661855686314264857495081466176522182568547230658852736914088344638887919744 (-725142744325088493800223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_15 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952174299021439899914656694524751694918802941267366210073629884926093621273406016139807716292824941165150144960633198804215611552783353713025215321825083874325275210497318460547103614099095264608592506706065630238052401988621179797009753541054592 (-3625086859220845708199409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_16 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953625946601023402291095129424077362835772096967322994083496105607073843133343554973284139471625384632153702778028591390824965422027617346458766914799594167840163032259227480851970908870084833530480904478340457609955947814979375416351520920813824 (-226651145842725676162171/49773437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_17 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953625946601023453855163080432151645684569238602606273179572703151730048181763415924361997418321285734477590128875326584019602013042841400742929817228619839016904183411527660157881269579348278349417645412446871981587764438099008122559387847475456 (-725283669904685013537723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_18 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953923246275777212574077148026378983522882688209554606795186386216781666578858356063579679554776518464691254179126899541394720819272841234395327510069223276559785238733325278095290842684826052371569464363710727753626132773231200198180938834645120 (-362669105291452264445553/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_19 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952941355103603919107971605446511201435907788491820760364037408624320856500645290659777989806254575090276473599983304398562958476537793898931081586744075245967800690274722842678809184094688088752552516292623292341736796076521414305832209199251712 (-725158070690938973450223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_20 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3952941355103603919107474217515991840521299903115317376889278932080810742244553854957556319819302429185657085124102248895042331760035109321323888292713383429410059740076111791852003621015308758525434470240045347342866479208591148592505706181673216 (-3625790398719266704254729/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_21 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953944943369615393182804089301321689557991175201034283070847606354205407488710342551979571024110557233378342210013835820049376873074173323682968041440237719075683949694713031584748890562957595778996003286005643601665664250980267203486030579933312 (-3626710990193813351624409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_22 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953702238063030984444818702995823093008763375108337841709012334089883975507222275235387381109582346729791340973688129105204059680879313860617920094768138972593497199674713278037953444549226926127857057335277405846188613214312737741140462145941634 (-3626488370675781560060001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0311_23 : ReplayLeaf 129 11 := (decodeReplayLeaf 16 3953812598911281636488946102309861585360635000372834940318298582812189890556049764746888559305268216057965754461839072952815516680947668544813425095080470437047939037778016573737749434937463366193008642902649462871990611144546831168946052178968706 (-362658955750129658029303/79637500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0311 : ChartTree 129 11 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0311_0)
            (.leaf leaf_relativeHlawka330Band3Box0311_1))
          (.leaf leaf_relativeHlawka330Band3Box0311_2))
        (.leaf leaf_relativeHlawka330Band3Box0311_3))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band3Box0311_4)
        (.leaf leaf_relativeHlawka330Band3Box0311_5)))
    (.split 0 true
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0311_6)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0311_7)
                  (.leaf leaf_relativeHlawka330Band3Box0311_8)))
              (.leaf leaf_relativeHlawka330Band3Box0311_9))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0311_10)
              (.leaf leaf_relativeHlawka330Band3Box0311_11)))
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0311_12)
              (.leaf leaf_relativeHlawka330Band3Box0311_13))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0311_14)
              (.leaf leaf_relativeHlawka330Band3Box0311_15))))
        (.split 2 true
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0311_16)
              (.leaf leaf_relativeHlawka330Band3Box0311_17))
            (.leaf leaf_relativeHlawka330Band3Box0311_18))
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0311_19)
              (.leaf leaf_relativeHlawka330Band3Box0311_20))
            (.leaf leaf_relativeHlawka330Band3Box0311_21))))
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band3Box0311_22)
        (.leaf leaf_relativeHlawka330Band3Box0311_23)))

private def supportIndex_relativeHlawka330Band3Box0311 {n : ℕ} (start : ℕ) (h : start+n≤129)
    (j : Fin n) : Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0311_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0311.support (supportIndex_relativeHlawka330Band3Box0311 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0311_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0311.support (supportIndex_relativeHlawka330Band3Box0311 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0311_through129 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0311.support (supportIndex_relativeHlawka330Band3Box0311 128 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0311 : ∀ j, ((model_relativeHlawka330Band3Box0311.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0311 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0311_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0311 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0311_through128 a
    rwa [hEq] at hValid
  by_cases ht129 : j.val<129
  · let a : Fin 1 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0311 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0311_through129 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0311_0_valid : leaf_relativeHlawka330Band3Box0311_0.Valid model_relativeHlawka330Band3Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0311_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_1_valid : leaf_relativeHlawka330Band3Box0311_1.Valid model_relativeHlawka330Band3Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0311_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_2_valid : leaf_relativeHlawka330Band3Box0311_2.Valid model_relativeHlawka330Band3Box0311 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0311_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_3_valid : leaf_relativeHlawka330Band3Box0311_3.Valid model_relativeHlawka330Band3Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0311_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_4_valid : leaf_relativeHlawka330Band3Box0311_4.Valid model_relativeHlawka330Band3Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0311_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_5_valid : leaf_relativeHlawka330Band3Box0311_5.Valid model_relativeHlawka330Band3Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0311_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_6_valid : leaf_relativeHlawka330Band3Box0311_6.Valid model_relativeHlawka330Band3Box0311 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0311_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_7_valid : leaf_relativeHlawka330Band3Box0311_7.Valid model_relativeHlawka330Band3Box0311 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0311_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_8_valid : leaf_relativeHlawka330Band3Box0311_8.Valid model_relativeHlawka330Band3Box0311 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0311_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_9_valid : leaf_relativeHlawka330Band3Box0311_9.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_10_valid : leaf_relativeHlawka330Band3Box0311_10.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_11_valid : leaf_relativeHlawka330Band3Box0311_11.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_12_valid : leaf_relativeHlawka330Band3Box0311_12.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_13_valid : leaf_relativeHlawka330Band3Box0311_13.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_14_valid : leaf_relativeHlawka330Band3Box0311_14.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_15_valid : leaf_relativeHlawka330Band3Box0311_15.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_16_valid : leaf_relativeHlawka330Band3Box0311_16.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_17_valid : leaf_relativeHlawka330Band3Box0311_17.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_18_valid : leaf_relativeHlawka330Band3Box0311_18.Valid model_relativeHlawka330Band3Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0311_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_19_valid : leaf_relativeHlawka330Band3Box0311_19.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_20_valid : leaf_relativeHlawka330Band3Box0311_20.Valid model_relativeHlawka330Band3Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_21_valid : leaf_relativeHlawka330Band3Box0311_21.Valid model_relativeHlawka330Band3Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0311_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_22_valid : leaf_relativeHlawka330Band3Box0311_22.Valid model_relativeHlawka330Band3Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0311_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0311_23_valid : leaf_relativeHlawka330Band3Box0311_23.Valid model_relativeHlawka330Band3Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0311_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0311 : tree_relativeHlawka330Band3Box0311.Valid model_relativeHlawka330Band3Box0311 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0311_0_valid,leaf_relativeHlawka330Band3Box0311_1_valid⟩,leaf_relativeHlawka330Band3Box0311_2_valid⟩,leaf_relativeHlawka330Band3Box0311_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0311_4_valid,leaf_relativeHlawka330Band3Box0311_5_valid⟩⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0311_6_valid,⟨leaf_relativeHlawka330Band3Box0311_7_valid,leaf_relativeHlawka330Band3Box0311_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0311_9_valid⟩,⟨leaf_relativeHlawka330Band3Box0311_10_valid,leaf_relativeHlawka330Band3Box0311_11_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0311_12_valid,leaf_relativeHlawka330Band3Box0311_13_valid⟩,⟨leaf_relativeHlawka330Band3Box0311_14_valid,leaf_relativeHlawka330Band3Box0311_15_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0311_16_valid,leaf_relativeHlawka330Band3Box0311_17_valid⟩,leaf_relativeHlawka330Band3Box0311_18_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0311_19_valid,leaf_relativeHlawka330Band3Box0311_20_valid⟩,leaf_relativeHlawka330Band3Box0311_21_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band3Box0311_22_valid,leaf_relativeHlawka330Band3Box0311_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0311 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0311.orders model_relativeHlawka330Band3Box0311.signs := by
    simpa only [model_relativeHlawka330Band3Box0311,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0311.orders model_relativeHlawka330Band3Box0311.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0311.orders model_relativeHlawka330Band3Box0311.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0311.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0310_0_valid
    · exact cap_relativeHlawka330Band3Box0310_1_valid
    · exact cap_relativeHlawka330Band3Box0310_2_valid
    · exact cap_relativeHlawka330Band3Box0310_3_valid
    · exact cap_relativeHlawka330Band3Box0310_4_valid
    · exact cap_relativeHlawka330Band3Box0310_7_valid
    · exact cap_relativeHlawka330Band3Box0310_5_valid
    · exact cap_relativeHlawka330Band3Box0311_7_valid
    · exact cap_relativeHlawka330Band3Box0311_8_valid
    · exact cap_relativeHlawka330Band3Box0311_9_valid
    · exact cap_relativeHlawka330Band3Box0310_6_valid
  have hExtra : model_relativeHlawka330Band3Box0311.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0311.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0311,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0311.signs i (model_relativeHlawka330Band3Box0311.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0311 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0311,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0311 valid_relativeHlawka330Band3Box0311
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0310 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0311 p ha hb X h he ht

#print axioms solution
