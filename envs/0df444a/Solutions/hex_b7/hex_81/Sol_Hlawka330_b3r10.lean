-- Prove2me | solution 1 for Hlawka330.b3r10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:53:30.727664+00:00
-- url     : https://prove2.me/submissions/8907e8b2-872b-4b24-a45d-409778c2b5e4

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
private def cap_relativeHlawka330Band3Box0100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_0_valid : cap_relativeHlawka330Band3Box0100_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_1_valid : cap_relativeHlawka330Band3Box0100_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_2_valid : cap_relativeHlawka330Band3Box0100_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_3_valid : cap_relativeHlawka330Band3Box0100_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_4_valid : cap_relativeHlawka330Band3Box0100_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_5_valid : cap_relativeHlawka330Band3Box0100_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_6_valid : cap_relativeHlawka330Band3Box0100_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_7 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000537/2000000000000:ℚ),(16257/50000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_7_valid : cap_relativeHlawka330Band3Box0100_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4988695873921/5000000000000:ℚ),(540951/50000000:ℚ),(540951/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_8_valid : cap_relativeHlawka330Band3Box0100_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_8) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_9 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999093091007/5000000000000:ℚ),(161363/50000000:ℚ),(177611/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_9_valid : cap_relativeHlawka330Band3Box0100_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_9) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999637235537/2000000000000:ℚ),(161363/50000000:ℚ),(32513/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_10_valid : cap_relativeHlawka330Band3Box0100_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_10) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_11 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996372545251/10000000000000:ℚ),(32271/10000000:ℚ),(32271/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_11_valid : cap_relativeHlawka330Band3Box0100_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_11) (p:=(69/20:ℚ)) (caps:=![⟨(175277459/2500000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(175277459/2500000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_12 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9952086603867/10000000000000:ℚ),(216023/20000000:ℚ),(2432701/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_12_valid : cap_relativeHlawka330Band3Box0100_12.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_12) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(31035188579/10000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_13 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9943657966367/10000000000000:ℚ),(2432701/100000000:ℚ),(877203/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_13_valid : cap_relativeHlawka330Band3Box0100_13.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_13) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0100_14 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0100_14_valid : cap_relativeHlawka330Band3Box0100_14.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0100_14) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0100 : ChartReplay 64 89 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n64 (by decide) (139/99:ℚ) 307848480217305809941218390950540396717344708747605704863086932095410208007505145245783461248896679023474836463689274205852293077230515848691644127758769740934957139038770818084801980951784455192900296580215594955932343883222672043701131714327311306488628192144648005676321065608482002516274213422133853981388787679522891771017544451026420144152347370339013003917043691044044371537698865650443180374565672446445094393684521615699615043304341793947123182290915437752574707109771181592862176533350067492248626403706270160210644671756731768796023870390138173665389484037431834572821856151864272555109507504473879941734097398622852665972225859894367954688632411642896970867756664244702646595291963728597848099394549073037620349107635878870813726046872635581760351732936647980878192203425268007046713117899346935313523490497191166402188571834120477798826390894247575557767044172817288451938632158317907047092318348460114346383331064541345050719140785369031802441791383075712570593688154551916351594583773608475323829458278308395088722132124817169301035203550675725446329072607687317186379943180720690888397103227381084824902333897984835348209731355322087307067169935693587093667650630787665072612663057578694051597899290904284936472469093664419791138119111125932329648026990101737315665592771797422341880680865496726217096183699660323651906841609156276884296696609233824577023255612321778141866414319818948307860940522091049631216548431062928007068972203802056763399897079513417505815755002362881235638557795314623020419984776531783468799910665729836184300184352875782821425669266277155210197077873428794430268645084541899502919128389649053625165940293209365421745763597711948419854082122769206391814834586663029283603919214047848534248707264609994217579138165436997988980178211471165977885263050044776620988774249984854103294606484423416992335710963100244520928866891814951934279939688318001544251364697015940701455615381233249714506415436331227495263003164077589682302978560897856777477515739027304635793114104410612824267239927101049013330162171692375514999224712370836543199546338527007397916871025464394126876583265357130709320034624075669884408964192865598050157260099699452169458295455004127601839207417215345092192778543257348521426899954110171440506621601989916316332018335219360653548326022299576716 j.val
  caps := ![cap_relativeHlawka330Band3Box0100_0,cap_relativeHlawka330Band3Box0100_1,cap_relativeHlawka330Band3Box0100_2,cap_relativeHlawka330Band3Box0100_3,cap_relativeHlawka330Band3Box0100_4,cap_relativeHlawka330Band3Box0100_5,cap_relativeHlawka330Band3Box0100_6,cap_relativeHlawka330Band3Box0100_7,cap_relativeHlawka330Band3Box0100_8,cap_relativeHlawka330Band3Box0100_9,cap_relativeHlawka330Band3Box0100_10,cap_relativeHlawka330Band3Box0100_11,cap_relativeHlawka330Band3Box0100_12,cap_relativeHlawka330Band3Box0100_13,cap_relativeHlawka330Band3Box0100_14]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0100_0 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929979839028531193760530911938766322296648590666911115047679233170130848643638819759492814205575856649531044005583082684843611364159588792738831877068717204586741676165251891522152541784327484534960018293960318536783925076141060260310996912931072 (-1131605450852895711/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_1 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929979812981599538308973410559107937242431971945051293595974085364867393289552095720755609849201682575664752315876183903236745153248503066743037356150486973282303246920878829050558981716971999169747784969015689233304033038280781409555989580972288 (-141450681154123713/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_2 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929346065094230789608763097320221386370657884752428900376114697414155515324588107737235352689203249144630665241571028851131058052474176001472114221020038659501468699381551623639034469169009062569485204440537762988086795787766727717030166659039488 (-565711482647650311/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_3 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3921794799218308709490032873468897704095015885823041685397179409155903518370631426519608647527145179649565187725292591836942250903050361655898679944017475092748634215063110861194844786575281697728052353752325727174392686384284599935794495945814144 (-70578039155584371/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_4 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929632867855639221685564966019243588715776546646346428883178412960665341075487747297927327238283432065245303320950558139405367477702023173593254137740053533539443421675248106302857331001603450996488939636840252659195578939694321744309702536167680 (-45260222336997993/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_5 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929346065094230789608763097320221386373226310485606817127697212005405578149563859594082605550286394107466948962838423652158955101511468320177057374042621012308928265166163520267334442374295827652040030269708393396699186227324030957461739962073344 (-2262845911412339253/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_6 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3919171612759186325610917762063651648186927095789781984802358350746409875427280434316102972386925762378480886474638638870312765589089561838430573790890338491750694694274501890974515546364592206164144660910870704632650003566005628459828880751444096 (-1128493295701126107/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_7 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930010444172900601806746465125813170319569187501494421399456295754730469743469094480986170043614198739212169462980937710629840939129236883693140739296030658952812623053157032346422991015312099699470625989147406630533852700561461633113822222844160 (-1131614243864048893/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_8 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3927931586485725180006955336743585253670766813910613219544696542507639656486534337000471282277924960890661973137900836070121095134149916167984343064107525692880289716156537522077139749504961470630270759590865494429974315267933236136490672262709504 (-22620313391272677/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_9 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3927081987678023073347829606253825983868090173032679276734885769891014675214192835081603995799797214689549141348513502811612215910957205021426744736325333170237331853560969026787541998729037992632434704551076962432683147767612026820465786153304321 (-565385514163999119/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_10 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930362859154451200187226168894520009447214320701251201245587856768362643502811518866965315995568049385478259411052465737268844789305119665182231572867053831102954628062811393864826714734119788231432388431745742564756621327829693531022297286819969 (-452686295521465901/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_11 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3927511996468149719197021703349296329427486525377413322108495488320686996334508648931682126791498001864330374410578458912678127143304962404169325750573554761359184645568371526698399877177141539067575450327417182184746286459565300365489148882026761 (-2261789704520930421/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_12 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930497599930471379958799445569011035204560547839155115216623584000050940076324100588579965563226126857891852508868618820249519677294919527539390925401015734773599601262138396971781117707717211620781194366750589125225310150555693630831157081768201 (-2263509069985905297/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_13 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3926288493960509954690565277001137223092559898854509925788433897057038980915802694560851147039319172268757608413160086320878387437901809693862636838496424475534249016758749488702425181627443884598534852944819782075696205356663248542380926591533313 (-1130542545872517639/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_14 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3926998012371259110127032329569924581640693586339859642021238335499090493758854263598816986138931077251852886492132480222594388916248359699748599069190921915341680655832487755299105917978981534422813709099779870539409875377257139330559348772405505 (-22614937038817071/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_15 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3925202988095313915069347101450161196215264434742531123770457007814820370592061318068692431156123971722050547006414186823161253743564786295314835531476931903825531915888032542336614119184012084735814372947477632367936005003092952736352917448364162 (-565114999702056691/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_16 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930474496302339385164634937636108086903255763833581728196337617754772890915084991750959954316736149458139172032587025973292872655660377109266252415909081638426027905283697767971098707729267196803472358432227058745813638031418494293734519288594689 (-2263495727428418073/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_17 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3924914283907915374053657059876512521051968171017974854795447913471818149683030484330032388727854584180212500421556864560974331752940107322018996347956373627058773463916906108515064238469807249888951273386305881634742127592927327685661011778064514 (-452058742202154761/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_18 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929162616556532600774791781040680657908861781604137808706173882061979977641961521849046478399363861101629532002653839468286336099776278598525794913571410202544699670633316863225795631139343948205494041491019637228304569308551445069825834707976320 (-1131370132649166711/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_19 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930063163162011052636912572232974891986771169699014220264252214361583543193252452927115024573754772546449011198074510310503014197288329978443064113221628570233839786195379055065467043289003930804438246807800426633870654208451123347856290476949760 (-1131629440539590093/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_20 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930477543793310176893611009267016744453500465980819581475051554939788521285924588540288968148802321814164365885288527670867269528297082990120111062174904472835423956726235369391889428541802654593606408195999544790782428300840024543866990290239745 (-2263497486755075309/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_21 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3930474392114613136111960900312159113371715839739064919017857527180515203707985337947993047806843026521931809772467089433730610935370931625925610592692645033136233657319136021078185407360970595812384265529956268935120236246722797664175971944595713 (-1131747839257192323/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_22 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3926781510277641412850124143799256108353743054437730925262416726994612957647575322993918062842958166182661607961533001056412861333432052699303976047385106302153794390958255537594626250238804893668847110502772515149339206154130737772812859913068674 (-2261369019781980091/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0100_23 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3929139799444645128735526229107928498761077074015084925553917254680105053532447445582308221037036233777266041809919517085963561520675887047613260505127827114493205955611444003090264001597810976407715018263345654582428508864162585215125716420989056 (-1131363562850764539/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0100 : ChartTree 89 15 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0100_0)
            (.leaf leaf_relativeHlawka330Band3Box0100_1))
          (.leaf leaf_relativeHlawka330Band3Box0100_2))
        (.leaf leaf_relativeHlawka330Band3Box0100_3))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0100_4)
          (.leaf leaf_relativeHlawka330Band3Box0100_5))
        (.leaf leaf_relativeHlawka330Band3Box0100_6)))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0100_7)
            (.leaf leaf_relativeHlawka330Band3Box0100_8))
          (.split 1 true
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0100_9)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band3Box0100_10)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0100_11)
                        (.leaf leaf_relativeHlawka330Band3Box0100_12))))
                  (.leaf leaf_relativeHlawka330Band3Box0100_13))
                (.leaf leaf_relativeHlawka330Band3Box0100_14))
              (.leaf leaf_relativeHlawka330Band3Box0100_15))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0100_16)
              (.leaf leaf_relativeHlawka330Band3Box0100_17))))
        (.leaf leaf_relativeHlawka330Band3Box0100_18))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0100_19)
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0100_20)
              (.leaf leaf_relativeHlawka330Band3Box0100_21))
            (.leaf leaf_relativeHlawka330Band3Box0100_22)))
        (.leaf leaf_relativeHlawka330Band3Box0100_23)))

private def supportIndex_relativeHlawka330Band3Box0100 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0100_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0100.support (supportIndex_relativeHlawka330Band3Box0100 0 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0100_through89 : ∀ j : Fin 25, ((model_relativeHlawka330Band3Box0100.support (supportIndex_relativeHlawka330Band3Box0100 64 (by decide) j)).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0100 : ∀ j, ((model_relativeHlawka330Band3Box0100.support j).witness).Valid supportGridRelative139d40n64 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0100 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0100_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0100 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0100_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0100_0_valid : leaf_relativeHlawka330Band3Box0100_0.Valid model_relativeHlawka330Band3Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0100_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_1_valid : leaf_relativeHlawka330Band3Box0100_1.Valid model_relativeHlawka330Band3Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0100_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_2_valid : leaf_relativeHlawka330Band3Box0100_2.Valid model_relativeHlawka330Band3Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0100_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_3_valid : leaf_relativeHlawka330Band3Box0100_3.Valid model_relativeHlawka330Band3Box0100 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0100_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_4_valid : leaf_relativeHlawka330Band3Box0100_4.Valid model_relativeHlawka330Band3Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0100_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_5_valid : leaf_relativeHlawka330Band3Box0100_5.Valid model_relativeHlawka330Band3Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0100_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_6_valid : leaf_relativeHlawka330Band3Box0100_6.Valid model_relativeHlawka330Band3Box0100 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0100_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_7_valid : leaf_relativeHlawka330Band3Box0100_7.Valid model_relativeHlawka330Band3Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0100_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_8_valid : leaf_relativeHlawka330Band3Box0100_8.Valid model_relativeHlawka330Band3Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0100_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_9_valid : leaf_relativeHlawka330Band3Box0100_9.Valid model_relativeHlawka330Band3Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0100_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_10_valid : leaf_relativeHlawka330Band3Box0100_10.Valid model_relativeHlawka330Band3Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0100_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_11_valid : leaf_relativeHlawka330Band3Box0100_11.Valid model_relativeHlawka330Band3Box0100 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0100_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_12_valid : leaf_relativeHlawka330Band3Box0100_12.Valid model_relativeHlawka330Band3Box0100 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0100_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_13_valid : leaf_relativeHlawka330Band3Box0100_13.Valid model_relativeHlawka330Band3Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0100_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_14_valid : leaf_relativeHlawka330Band3Box0100_14.Valid model_relativeHlawka330Band3Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0100_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_15_valid : leaf_relativeHlawka330Band3Box0100_15.Valid model_relativeHlawka330Band3Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0100_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_16_valid : leaf_relativeHlawka330Band3Box0100_16.Valid model_relativeHlawka330Band3Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0100_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_17_valid : leaf_relativeHlawka330Band3Box0100_17.Valid model_relativeHlawka330Band3Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0100_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_18_valid : leaf_relativeHlawka330Band3Box0100_18.Valid model_relativeHlawka330Band3Box0100 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0100_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_19_valid : leaf_relativeHlawka330Band3Box0100_19.Valid model_relativeHlawka330Band3Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0100_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_20_valid : leaf_relativeHlawka330Band3Box0100_20.Valid model_relativeHlawka330Band3Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0100_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_21_valid : leaf_relativeHlawka330Band3Box0100_21.Valid model_relativeHlawka330Band3Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0100_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_22_valid : leaf_relativeHlawka330Band3Box0100_22.Valid model_relativeHlawka330Band3Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0100_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0100_23_valid : leaf_relativeHlawka330Band3Box0100_23.Valid model_relativeHlawka330Band3Box0100 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0100_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0100 : tree_relativeHlawka330Band3Box0100.Valid model_relativeHlawka330Band3Box0100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0100_0_valid,leaf_relativeHlawka330Band3Box0100_1_valid⟩,leaf_relativeHlawka330Band3Box0100_2_valid⟩,leaf_relativeHlawka330Band3Box0100_3_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0100_4_valid,leaf_relativeHlawka330Band3Box0100_5_valid⟩,leaf_relativeHlawka330Band3Box0100_6_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0100_7_valid,leaf_relativeHlawka330Band3Box0100_8_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0100_9_valid,⟨leaf_relativeHlawka330Band3Box0100_10_valid,⟨leaf_relativeHlawka330Band3Box0100_11_valid,leaf_relativeHlawka330Band3Box0100_12_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0100_13_valid⟩,leaf_relativeHlawka330Band3Box0100_14_valid⟩,leaf_relativeHlawka330Band3Box0100_15_valid⟩,⟨leaf_relativeHlawka330Band3Box0100_16_valid,leaf_relativeHlawka330Band3Box0100_17_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0100_18_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0100_19_valid,⟨⟨leaf_relativeHlawka330Band3Box0100_20_valid,leaf_relativeHlawka330Band3Box0100_21_valid⟩,leaf_relativeHlawka330Band3Box0100_22_valid⟩⟩,leaf_relativeHlawka330Band3Box0100_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0100 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0100.orders model_relativeHlawka330Band3Box0100.signs := by
    simpa only [model_relativeHlawka330Band3Box0100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0100.orders model_relativeHlawka330Band3Box0100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0100.orders model_relativeHlawka330Band3Box0100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0100.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0100_0_valid
    · exact cap_relativeHlawka330Band3Box0100_1_valid
    · exact cap_relativeHlawka330Band3Box0100_2_valid
    · exact cap_relativeHlawka330Band3Box0100_3_valid
    · exact cap_relativeHlawka330Band3Box0100_4_valid
    · exact cap_relativeHlawka330Band3Box0100_5_valid
    · exact cap_relativeHlawka330Band3Box0100_6_valid
    · exact cap_relativeHlawka330Band3Box0100_7_valid
    · exact cap_relativeHlawka330Band3Box0100_8_valid
    · exact cap_relativeHlawka330Band3Box0100_9_valid
    · exact cap_relativeHlawka330Band3Box0100_10_valid
    · exact cap_relativeHlawka330Band3Box0100_11_valid
    · exact cap_relativeHlawka330Band3Box0100_12_valid
    · exact cap_relativeHlawka330Band3Box0100_13_valid
    · exact cap_relativeHlawka330Band3Box0100_14_valid
  have hExtra : model_relativeHlawka330Band3Box0100.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0100.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0100.signs i (model_relativeHlawka330Band3Box0100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0100 p (69/20 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n64,support_relativeHlawka330Band3Box0100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0100 valid_relativeHlawka330Band3Box0100
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0100 p ha hb X h he ht

#print axioms solution
