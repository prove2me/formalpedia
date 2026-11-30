-- Prove2me | solution 1 for Hlawka330.b3r14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:58:00.435206+00:00
-- url     : https://prove2.me/submissions/1eca9130-f600-4274-ab4c-4043c7f0784b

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

def gridExponentsRelative139d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220071668478, 10220071668481), (10441515607618, 10441515607621), (10664319387272, 10664319387275),
  (10888470874314, 10888470874317), (11113958221262, 11113958221265), (11340769855502, 11340769855505), (11568894469059, 11568894469062),
  (11798321008895, 11798321008898), (12029038667690, 12029038667693), (12261036875076, 12261036875079), (12494305289305, 12494305289308),
  (12728833789309, 12728833789312), (12964612467143, 12964612467146), (13201631620781, 13201631620784), (13439881747243, 13439881747246),
  (13679353536037, 13679353536040), (13920037862895, 13920037862898), (14161925783791, 14161925783794), (14405008529221, 14405008529224),
  (14649277498726, 14649277498729), (14894724255660, 14894724255663), (15141340522173, 15141340522176), (15389118174404, 15389118174407),
  (15638049237876, 15638049237879), (15888125883080, 15888125883083), (16139340421235, 16139340421238), (16391685300220, 16391685300223),
  (16645153100666, 16645153100669), (16899736532204, 16899736532207), (17155428429850, 17155428429853), (17412221750543, 17412221750546),
  (17670109569798, 17670109569801), (17929085078498, 17929085078501), (18189141579796, 18189141579799), (18450272486139, 18450272486142),
  (18712471316391, 18712471316394), (18975731693069, 18975731693072), (19240047339671, 19240047339674), (19505412078100, 19505412078103),
  (19771819826181, 19771819826184), (20039264595261, 20039264595264), (20307740487892, 20307740487895), (20577241695592, 20577241695595),
  (20847762496685, 20847762496688), (21119297254207, 21119297254210), (21391840413889, 21391840413892), (21665386502196, 21665386502199),
  (21939930124439, 21939930124442), (22215465962947, 22215465962950), (22491988775286, 22491988775289), (22769493392551, 22769493392554),
  (23047974717697, 23047974717700), (23327427723934, 23327427723937), (23607847453160, 23607847453163), (23889229014447, 23889229014450),
  (24171567582581, 24171567582584), (24454858396627, 24454858396630), (24739096758555, 24739096758558), (25024278031897, 25024278031900),
  (25310397640446, 25310397640449), (25597451066990, 25597451066993), (25885433852089, 25885433852092), (26174341592879, 26174341592882),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative139d40n64[i.val]!⟩

theorem supportGridValidRelative139d40n64 : supportGridRelative139d40n64.Valid (139/99:ℚ) (139/99:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0140_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_0_valid : cap_relativeHlawka330Band3Box0140_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_1_valid : cap_relativeHlawka330Band3Box0140_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_2_valid : cap_relativeHlawka330Band3Box0140_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_3_valid : cap_relativeHlawka330Band3Box0140_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_4_valid : cap_relativeHlawka330Band3Box0140_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_4) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_5_valid : cap_relativeHlawka330Band3Box0140_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968949266003/10000000000000:ℚ),(540951/50000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_6_valid : cap_relativeHlawka330Band3Box0140_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9943657966367/10000000000000:ℚ),(2432701/100000000:ℚ),(877203/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_7_valid : cap_relativeHlawka330Band3Box0140_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_7) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_8_valid : cap_relativeHlawka330Band3Box0140_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9968949266003/10000000000000:ℚ),(1757301/100000000:ℚ),(540951/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_9_valid : cap_relativeHlawka330Band3Box0140_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_9) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0140_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9943657966367/10000000000000:ℚ),(877203/50000000:ℚ),(2432701/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0140_10_valid : cap_relativeHlawka330Band3Box0140_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0140_10) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0140 : ChartReplay 64 91 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n64 (by decide) (139/99:ℚ) 3933537012902559941827553284318394931283270176981950491464815551722054485246303854767185117049438557159006522203404989214426605275700656220774112120089060678447522548874698398310617695987892744919738169129292889162320818132187619015483736405020208151027815136429609629638193114786943677321968184875482582348602721055103825589036912969062176901814772613580284865255569590779665166857779786531628491214582103599302189700770228411000666877720597858601762100245060932795833724871315106755161161925821661422787061893075897018499944219972967144893924476069102314667678575379741816338908798129999167333703840156507485280257941109076462726471330939724911846016672197252060911394124427184455453814503613273383975968788485738922205982299692183379490255391943516523785943442564637113153392053148156322181125241362845786106016559756081561721217354260427758155817088552380017508741347107897758186537130635184839330696139512970567831249557736142407954932142928704790607463909284988203330660396014351471302445494500824453156199378996505184057721223542867278828124101766782456363923407333873536009780512918742026094402993516681520681492990898870060435297084204039782053460060256604154118975005734121809829214445771814354224910165686172390625501459704174244645340140825273316773383016289403282531564477639393455051861337704208053539898743142229398863317912487960726272012140474244262196647118316748317760542627132191293842815235494986894054449249567518212883801538175948709438128253159379287666596924082921166135088373405993247021447982719638489598323921835147948960249775216927839988423453317600179321098854925715075374506715913390080111346611957816031003631000661134608272205287651482321597811194673309168521103131831976035980897732019876436808303448830845237444898196623817103288700160220019734718498357526119088639041495823023467933527090818149549083566443022594637560939186035336153633493307548845163301067361213396617124732784282179423474189233448682973538655257771274968170064381712392833732565466709051133379105098936891763759972126885429124874034783160828618976617888635851731179673022820211401167485684576870299004639748843076744552453842508804391762756924348495427142063157939503105707502191367334607231240797628631473248995337394554756391029373706739929039789565716923552068247778233661772871457337138752634812937700167436263415912565072662593884699859082792969 j.val
  caps := ![cap_relativeHlawka330Band3Box0140_0,cap_relativeHlawka330Band3Box0140_1,cap_relativeHlawka330Band3Box0140_2,cap_relativeHlawka330Band3Box0140_3,cap_relativeHlawka330Band3Box0140_4,cap_relativeHlawka330Band3Box0140_5,cap_relativeHlawka330Band3Box0140_6,cap_relativeHlawka330Band3Box0140_7,cap_relativeHlawka330Band3Box0140_8,cap_relativeHlawka330Band3Box0140_9,cap_relativeHlawka330Band3Box0140_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0140_0 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3920938975194007294865752236392034202742522447653808666083417854842841203528864535920310842755956415208411915802225597458840514312338662529691795312966873204870073162440483447647989693838388583330591598084752342451585637074880974122158196104593664 (-90320176794244833/20000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_1 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928958460708388656857608526222679026892266409058853095234177991633491277558896106242841944086484797284594275400123058064643258981527067056957402129576479120833393150904312237893365158693106609280307573637580346374812288565019350223410291509297281 (-141413917872237741/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_2 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3929274904877705258939777655830171474307861953748005752910297624134271767232148525597834351746242749534433441250456795796101559583687283226262440851539039962325066185408087443857987354794588498792450795223696562778070114788600013192238002990973186 (-1131402477251692779/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_3 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930514816952112390494580650216320661920200297290289781645467428450040151422533340181362790752437367113871504291735152626973997465056997570620926037304759852144198602008044182373456922120437572753300590442040118167266019482798823538958479519613184 (-2263519008912595047/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_4 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3929709081176852288781029672975952574827019007250297259121630267691135624918844551491460050817056100233954740295811835767306430849830312955693520565336636054721428285671606289709445462858781654150011522412213704436694052495529587919321209641029761 (-1131527482514576907/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_5 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928374358272227350094296269044272335186447851177887464710382343996344909655355675717294853400955243619449545153334801622186209364801083854458777980950894805386524632434245332611076130985420883863122791809601972293684841817195521867713268921045121 (-1131143159710707471/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_6 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930209104118523654961474365404398020729377331611504559321393869152479336965951778227824797748463655957901680669208172602630859481355006625356181894463639181286648295595958241095907374408280058790222910101949227612950637280331977453143548593406213 (-2263342890184773669/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_7 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928617089625742463559712806941275065190178270132855862031211539137115553723485947085416599070936551520014854344438132990316372094199793643075975337794312918224847376263834611328613250539460139351959092160921817922509772147915069329750531471540485 (-1131213055924893879/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_8 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930207749678092359531609178490805590480044202734428313119057231633940577574162419383985937863642518400128333654693069108146760388661528806869294003452784012500774638792636771429791223266351975558298379249568147072463813544275338009734199392505985 (-565835536543207191/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_9 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928465314156600577433077184354181628069959675782711186516987915648789464896786264757809238782930354746171676247320961409921816945170386598945124280352054915701784011292411936245858042283454389766911557871839190301851965781834713147242908387893378 (-1131169352223013779/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_10 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930023910436423019678100097840375482096480398732430851097085780594931709474425106351812014292387691173917067659083817235789609212315042245864093015552361667056356106988749111731368151936593438457383677918558129848736602117435961641670978067988738 (-1414522688792181/312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_11 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3929994763920210899249866949152546594675913709475047990709803836266480542168369762322007449090453326334182385633373267397494036768720689368147495133318424090938320737756653114973208981164631315649995968002712827081977298470765926756702434815062144 (-1131609745257561843/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_12 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930333087511885002303437245968542331848850696493638031301285492404762109515942332039711376266429896673776785693561472543150823200907751838469675642111830437793290654286822263591338333945525914293162373300216884932752066442156010050444116473630851 (-2263414313254090359/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_13 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928463516918335482154026798459619078338318040407575081709427748235505021688998136214887006061773332004731973361201595880257940986286061569619154054215726834357107423380670861007658949183668408741187038498698687255661750352473528512750599542845568 (-141396103539711087/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_14 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3930485227638066972239695899183104112773445424488480084008726308762386383662279355575834324840466386957556621302384610630624838871237891829466852499275363707503301507636022344373006111326000246825981920641262173769585695403580025698241609496232196 (-11317509701739897/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0140_15 : ReplayLeaf 91 11 := (decodeReplayLeaf 16 3928977735437608719820341752579981462165462051214525210086807265958918572185195005754246952736873653418167011341962768599563881390802494763846722122017435281772909642029323085323792496048376597374715860892951666543741839188924980493924861767287044 (-2262633798967103859/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0140 : ChartTree 91 11 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0140_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0140_1)
        (.leaf leaf_relativeHlawka330Band3Box0140_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0140_3)
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0140_4)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0140_5)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0140_6)
                (.leaf leaf_relativeHlawka330Band3Box0140_7))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0140_8)
                (.leaf leaf_relativeHlawka330Band3Box0140_9)))))
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0140_10)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0140_11)
            (.split 0 true
              (.split 1 true
                (.leaf leaf_relativeHlawka330Band3Box0140_12)
                (.leaf leaf_relativeHlawka330Band3Box0140_13))
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0140_14)
                (.leaf leaf_relativeHlawka330Band3Box0140_15)))))))

private def supportIndex_relativeHlawka330Band3Box0140 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0140_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0140.support (supportIndex_relativeHlawka330Band3Box0140 0 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0140_through91 : ∀ j : Fin 27, ((model_relativeHlawka330Band3Box0140.support (supportIndex_relativeHlawka330Band3Box0140 64 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0140 : ∀ j, ((model_relativeHlawka330Band3Box0140.support j).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0140 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0140_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0140 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0140_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0140_0_valid : leaf_relativeHlawka330Band3Box0140_0.Valid model_relativeHlawka330Band3Box0140 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0140_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_1_valid : leaf_relativeHlawka330Band3Box0140_1.Valid model_relativeHlawka330Band3Box0140 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0140_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_2_valid : leaf_relativeHlawka330Band3Box0140_2.Valid model_relativeHlawka330Band3Box0140 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0140_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_3_valid : leaf_relativeHlawka330Band3Box0140_3.Valid model_relativeHlawka330Band3Box0140 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0140_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_4_valid : leaf_relativeHlawka330Band3Box0140_4.Valid model_relativeHlawka330Band3Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0140_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_5_valid : leaf_relativeHlawka330Band3Box0140_5.Valid model_relativeHlawka330Band3Box0140 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0140_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_6_valid : leaf_relativeHlawka330Band3Box0140_6.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0140_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_7_valid : leaf_relativeHlawka330Band3Box0140_7.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0140_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_8_valid : leaf_relativeHlawka330Band3Box0140_8.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0140_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_9_valid : leaf_relativeHlawka330Band3Box0140_9.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0140_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_10_valid : leaf_relativeHlawka330Band3Box0140_10.Valid model_relativeHlawka330Band3Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0140_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_11_valid : leaf_relativeHlawka330Band3Box0140_11.Valid model_relativeHlawka330Band3Box0140 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0140_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_12_valid : leaf_relativeHlawka330Band3Box0140_12.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0140_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_13_valid : leaf_relativeHlawka330Band3Box0140_13.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0140_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_14_valid : leaf_relativeHlawka330Band3Box0140_14.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0140_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0140_15_valid : leaf_relativeHlawka330Band3Box0140_15.Valid model_relativeHlawka330Band3Box0140 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0140) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0140_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0140 : tree_relativeHlawka330Band3Box0140.Valid model_relativeHlawka330Band3Box0140 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0140_0_valid,⟨leaf_relativeHlawka330Band3Box0140_1_valid,leaf_relativeHlawka330Band3Box0140_2_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0140_3_valid,⟨⟨leaf_relativeHlawka330Band3Box0140_4_valid,⟨leaf_relativeHlawka330Band3Box0140_5_valid,⟨⟨leaf_relativeHlawka330Band3Box0140_6_valid,leaf_relativeHlawka330Band3Box0140_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0140_8_valid,leaf_relativeHlawka330Band3Box0140_9_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band3Box0140_10_valid,⟨leaf_relativeHlawka330Band3Box0140_11_valid,⟨⟨leaf_relativeHlawka330Band3Box0140_12_valid,leaf_relativeHlawka330Band3Box0140_13_valid⟩,⟨leaf_relativeHlawka330Band3Box0140_14_valid,leaf_relativeHlawka330Band3Box0140_15_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0140 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0140.orders model_relativeHlawka330Band3Box0140.signs := by
    simpa only [model_relativeHlawka330Band3Box0140,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0140.orders model_relativeHlawka330Band3Box0140.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0140.orders model_relativeHlawka330Band3Box0140.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0140.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0140_0_valid
    · exact cap_relativeHlawka330Band3Box0140_1_valid
    · exact cap_relativeHlawka330Band3Box0140_2_valid
    · exact cap_relativeHlawka330Band3Box0140_3_valid
    · exact cap_relativeHlawka330Band3Box0140_4_valid
    · exact cap_relativeHlawka330Band3Box0140_5_valid
    · exact cap_relativeHlawka330Band3Box0140_6_valid
    · exact cap_relativeHlawka330Band3Box0140_7_valid
    · exact cap_relativeHlawka330Band3Box0140_8_valid
    · exact cap_relativeHlawka330Band3Box0140_9_valid
    · exact cap_relativeHlawka330Band3Box0140_10_valid
  have hExtra : model_relativeHlawka330Band3Box0140.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0140.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0140,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0140.signs i (model_relativeHlawka330Band3Box0140.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0140 p (69/20 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n64,support_relativeHlawka330Band3Box0140,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0140 valid_relativeHlawka330Band3Box0140
private def cap_relativeHlawka330Band3Box0141_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0141_1_valid : cap_relativeHlawka330Band3Box0141_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0141_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0141_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0141_2_valid : cap_relativeHlawka330Band3Box0141_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0141_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0141 : ChartReplay 64 63 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n64 (by decide) (139/99:ℚ) 57303314837527970089108518092412691227212225605333403736280257017870093491249827297840564694399317329272376035647185236567199378881509468878308284085747773656060336713464416827822652821624164926079419699276429545978564712059290395477961013674479432977604796693589480928725015973012498930564771486683209849746482586432328290519977804564271785918378358772862123015848234710829004957888457590646424425888376540948773336749814068033562118727106316303800216797838989564095359360517036063393974334547277167793389402606067651959432446970511349510188348502530631274271661299086226856123060961308587275393200273824879386381004498145777001475050105102024335450012004062027256836120286590856101643821288347446743010265841921964324168350803978924518373212287100613845830634839535029122107460892955758763840650503743605680897797842178244716443347336076290066243491430206987817062979944958800105209710061306020957272723591232023001043478466385523541210161941828295216726281568228229225457336592401586810290380537396135593477659729782321837053023259411352461607340810897327896070581724245482252646601633986148324265377533448945685846340543208025630063596649753408356701019448955192119370703213777412600710995611323850076618108439385789283407545080640845911814915998166806837221205872531909480064117324015008868211687496202539041013842930923239872413760052576863623670688235913760842096859161912385360852410839358342071242312185162807411113541988618628994166392170438673171979843103905932256019997568506580752818451322873365313246521900246771401149382952658351450685089497587785332972892952952066446219678137765818321706763489491940813757295446965 j.val
  caps := ![cap_relativeHlawka330Band3Box0140_1,cap_relativeHlawka330Band3Box0141_1,cap_relativeHlawka330Band3Box0141_2,cap_relativeHlawka330Band3Box0140_0,cap_relativeHlawka330Band3Box0140_3,cap_relativeHlawka330Band3Box0140_4,cap_relativeHlawka330Band3Box0140_5,cap_relativeHlawka330Band3Box0140_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0141_0 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3930172247710623929880876484189665077100271412104180116885219373624543054330094830241933847066489792903794311315192539445301831708645265021786910784496360953644825692608323686876769061890085428256899216697966214147655414464824016090999152812232833 (-45266434435525587/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_1 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3917921255865295388498800530578666370085467747780901800140931216729133298896428181690990100122484540899757065544874124185848096674301200800687548540915894499087851371391674152855678108118796374579663374670056273483455449711210824386935121622147201 (-1128133287452835243/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_2 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3930106713631275240081448237591355836581133454706065049276438057311028922074808565340156877157846611954438062010873616157746496514908795046355695898568349055337425840739821517882908265087078427241020703147902508039524982235522247069747197426421889 (-2263283955463810797/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_3 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3929216299282103145994803007191527724576239712804707406601323189182705688936107306498690364302527371745556731861901650016512233969511106650660100346262993388852708124533843491331577642295067392881603201118853915701338842361423018708016952934469760 (-565692794870762907/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_4 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3929218930022172767515947278078089514855636826686616520646998204073936154414850189340289347966660901667388935192864410594953151263946295642588274373321231168173086773876250884694990041503703787683862590428160151079658321815621285024609236105003269 (-2262772713542245731/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_5 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3929450226772813290231588044443775681197306038025285126543401579343152167229907449913318116152113265319487945840733311845914868626450078093538050225419256745941890610690654548022025002516057865654194107199230382665163267244109353886326742148153605 (-141431616756873579/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_6 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3928372587080892873214096068232659231265523270270828036709952229652845703612284849350892465050850400727512543618495113240891130343847074954381798537998275663336717986036847590894515364514045993335881638264521774924031457281823258761704704433946887 (-141392830600312371/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_7 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3927958883669809299016869949887693155096583614979308672361465070538241259738716223935806805509608881433969737680785895367311022869378053424815204247593395012586879678285274517360271657204362721290631726865228489146005174274089410876202943637426304 (-1131023534636201289/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_8 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3929939101627855512358110541124846550658967213391483293438969283230789238641626805478312608730862980526671558345493338774783016655836807585400820980576274931779676206068448285635362710133637036643761162341808860265419334311095326187640029466034437 (-2263187451497497359/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0141_9 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3928379932315542081872243486747296532073565416320916690653618662265054795373899208898666820177611681573987546097385438891471161941469988699116204823941728024916760880568004457784413814603439105946093687703027569526308071334299464105416088884314375 (-1131144767298074643/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0141 : ChartTree 63 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0141_0)
        (.leaf leaf_relativeHlawka330Band3Box0141_1))
      (.leaf leaf_relativeHlawka330Band3Box0141_2))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0141_3)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0141_4)
            (.leaf leaf_relativeHlawka330Band3Box0141_5)))
        (.leaf leaf_relativeHlawka330Band3Box0141_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0141_7)
          (.leaf leaf_relativeHlawka330Band3Box0141_8))
        (.leaf leaf_relativeHlawka330Band3Box0141_9)))

private theorem support_relativeHlawka330Band3Box0141 : ∀ j, ((model_relativeHlawka330Band3Box0141.support j).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0141_0_valid : leaf_relativeHlawka330Band3Box0141_0.Valid model_relativeHlawka330Band3Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0141_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_1_valid : leaf_relativeHlawka330Band3Box0141_1.Valid model_relativeHlawka330Band3Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0141_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_2_valid : leaf_relativeHlawka330Band3Box0141_2.Valid model_relativeHlawka330Band3Box0141 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0141_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_3_valid : leaf_relativeHlawka330Band3Box0141_3.Valid model_relativeHlawka330Band3Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0141_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_4_valid : leaf_relativeHlawka330Band3Box0141_4.Valid model_relativeHlawka330Band3Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0141_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_5_valid : leaf_relativeHlawka330Band3Box0141_5.Valid model_relativeHlawka330Band3Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0141_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_6_valid : leaf_relativeHlawka330Band3Box0141_6.Valid model_relativeHlawka330Band3Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0141_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_7_valid : leaf_relativeHlawka330Band3Box0141_7.Valid model_relativeHlawka330Band3Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0141_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_8_valid : leaf_relativeHlawka330Band3Box0141_8.Valid model_relativeHlawka330Band3Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0141_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0141_9_valid : leaf_relativeHlawka330Band3Box0141_9.Valid model_relativeHlawka330Band3Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0141_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0141 : tree_relativeHlawka330Band3Box0141.Valid model_relativeHlawka330Band3Box0141 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band3Box0141_0_valid,leaf_relativeHlawka330Band3Box0141_1_valid⟩,leaf_relativeHlawka330Band3Box0141_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0141_3_valid,⟨leaf_relativeHlawka330Band3Box0141_4_valid,leaf_relativeHlawka330Band3Box0141_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0141_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0141_7_valid,leaf_relativeHlawka330Band3Box0141_8_valid⟩,leaf_relativeHlawka330Band3Box0141_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0141 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0141.orders model_relativeHlawka330Band3Box0141.signs := by
    simpa only [model_relativeHlawka330Band3Box0141,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0141.orders model_relativeHlawka330Band3Box0141.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0141.orders model_relativeHlawka330Band3Box0141.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0141.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0140_1_valid
    · exact cap_relativeHlawka330Band3Box0141_1_valid
    · exact cap_relativeHlawka330Band3Box0141_2_valid
    · exact cap_relativeHlawka330Band3Box0140_0_valid
    · exact cap_relativeHlawka330Band3Box0140_3_valid
    · exact cap_relativeHlawka330Band3Box0140_4_valid
    · exact cap_relativeHlawka330Band3Box0140_5_valid
    · exact cap_relativeHlawka330Band3Box0140_2_valid
  have hExtra : model_relativeHlawka330Band3Box0141.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0141.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0141,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0141.signs i (model_relativeHlawka330Band3Box0141.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0141 p (69/20 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n64,support_relativeHlawka330Band3Box0141,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0141 valid_relativeHlawka330Band3Box0141
private def model_relativeHlawka330Band3Box0142 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n64 (by decide) (139/99:ℚ) 166172168046469665825219750731680750424600997804133717344676554636055884681087401341298716428826768949569481495239139340264661004179401692032772964957651819735293296910162725284279530488383860490195779977150466908758783027456615362609984757208186307772017866102046064295180984717095746222011759884783934128982359542100465481999100053372630365863865017783467398090752037571098200014824556916008160786085173257555035349700539274600061447076945799914912637882027728524450851299741222248441787300963815130749990836716213786970686519874272666158251361710273287742198585712447805829907012497451661370631977969243038365020201906165213137506813554928468658082319080264101177592759281091785786486804424813425983428822586966328476805474296546655565194828260452430530439656127103536004783242662869919154409284400698928821676376948353015902215323334966753973150470518815567440958801846322013692645159036735688900258295171202191590456661919215828963285116921136927997369419828583347499034531537132 j.val
  caps := ![cap_relativeHlawka330Band3Box0140_1,cap_relativeHlawka330Band3Box0140_0,cap_relativeHlawka330Band3Box0140_2,cap_relativeHlawka330Band3Box0140_3,cap_relativeHlawka330Band3Box0141_1,cap_relativeHlawka330Band3Box0140_4,cap_relativeHlawka330Band3Box0141_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0142_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3930194283414570149482055831466147562669906603101044113635195177552174854466972897677406899351292670578014304575507360509548526736793073541386508681971508287328712829457508059468458503502056513134862520298391832008727154117832916675468307439526017 (-2263334395348312347/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3929540765906285130679261813180714878830404993895441389033686033601676032531237865483704881433232061872413409675703646512045165776585745076520476964994828500403259695187924328106758969653225353842971481843279386227406047952798425228503940620705921 (-90518322875364843/20000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3928790327766340974126409670045452887097381228285864414944288821620880813442712070791356905774737269894184156237167354750064661498563720859718421365399520880367395150644678842553278867477059190281298198705878777358808059109915775920048029910057088 (-22625258788592559/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3930035918071789192474346496580512879529001699397097679456085790846982042905885852093367340808081607971129324001840840684275504509157813358356739912917095435698829889376479457235023301790977351908532406776268266099661234675668074557033101319438597 (-2263243237413659631/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3928635504806227455264035044198434446310817456733921839669241311853562076559952437050829035872803923231211994708173180105948575881198705422895331182733360538111054001384991877752744886863155740472474064876669722477445122326415481600640799199846528 (-45248734561507059/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3929831501754331290949166342844188559963265630688607638636499835580439174017115827128004939928437320717760945422321865731704428335154692412573830881747202554092051544177892136918767844363586580478470484725893159073524914166161756606794270614978821 (-1131562725369064689/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0142_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3927895042641000801958380983495388513878842720013961660024968940882678761247124066369614336921523874062782464169391081071169900683366413402374800622607562288739274414321767473698958305808981335742436046534923053086815424033611148933557839975121154 (-2262010306450444047/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0142 : ChartTree 38 7 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0142_0)
      (.leaf leaf_relativeHlawka330Band3Box0142_1))
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0142_2)
          (.leaf leaf_relativeHlawka330Band3Box0142_3))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0142_4)
          (.leaf leaf_relativeHlawka330Band3Box0142_5)))
      (.leaf leaf_relativeHlawka330Band3Box0142_6))

private theorem support_relativeHlawka330Band3Box0142 : ∀ j, ((model_relativeHlawka330Band3Box0142.support j).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0142_0_valid : leaf_relativeHlawka330Band3Box0142_0.Valid model_relativeHlawka330Band3Box0142 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0142_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_1_valid : leaf_relativeHlawka330Band3Box0142_1.Valid model_relativeHlawka330Band3Box0142 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0142_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_2_valid : leaf_relativeHlawka330Band3Box0142_2.Valid model_relativeHlawka330Band3Box0142 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0142_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_3_valid : leaf_relativeHlawka330Band3Box0142_3.Valid model_relativeHlawka330Band3Box0142 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0142_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_4_valid : leaf_relativeHlawka330Band3Box0142_4.Valid model_relativeHlawka330Band3Box0142 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0142_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_5_valid : leaf_relativeHlawka330Band3Box0142_5.Valid model_relativeHlawka330Band3Box0142 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0142_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0142_6_valid : leaf_relativeHlawka330Band3Box0142_6.Valid model_relativeHlawka330Band3Box0142 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0142) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0142_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0142 : tree_relativeHlawka330Band3Box0142.Valid model_relativeHlawka330Band3Box0142 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0142_0_valid,leaf_relativeHlawka330Band3Box0142_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0142_2_valid,leaf_relativeHlawka330Band3Box0142_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0142_4_valid,leaf_relativeHlawka330Band3Box0142_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0142_6_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0142 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0142.orders model_relativeHlawka330Band3Box0142.signs := by
    simpa only [model_relativeHlawka330Band3Box0142,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0142.orders model_relativeHlawka330Band3Box0142.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0142.orders model_relativeHlawka330Band3Box0142.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0142.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0140_1_valid
    · exact cap_relativeHlawka330Band3Box0140_0_valid
    · exact cap_relativeHlawka330Band3Box0140_2_valid
    · exact cap_relativeHlawka330Band3Box0140_3_valid
    · exact cap_relativeHlawka330Band3Box0141_1_valid
    · exact cap_relativeHlawka330Band3Box0140_4_valid
    · exact cap_relativeHlawka330Band3Box0141_2_valid
  have hExtra : model_relativeHlawka330Band3Box0142.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0142.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0142,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0142.signs i (model_relativeHlawka330Band3Box0142.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0142 p (69/20 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n64,support_relativeHlawka330Band3Box0142,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0142 valid_relativeHlawka330Band3Box0142
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0140 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0141 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0142 p ha hb X h he ht

#print axioms solution
