-- Prove2me | solution 1 for Hlawka330.b1r49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:43:32.063705+00:00
-- url     : https://prove2.me/submissions/4d8ebabd-7fe0-4762-a33d-b732bdafe236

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

def gridExponentsRelative541d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222592521713, 10222592521716), (10446627854559, 10446627854562), (10672093276729, 10672093276732),
  (10898976367410, 10898976367413), (11127264995328, 11127264995331), (11356947307883, 11356947307886), (11588011720853, 11588011720856),
  (11820446908601, 11820446908604), (12054241794788, 12054241794791), (12289385543533, 12289385543536), (12525867551004, 12525867551007),
  (12763677437411, 12763677437414), (13002805039380, 13002805039383), (13243240402681, 13243240402684), (13484973775287, 13484973775290),
  (13727995600757, 13727995600760), (13972296511907, 13972296511910), (14217867324766, 14217867324769), (14464699032798, 14464699032801),
  (14712782801370, 14712782801373), (14962109962458, 14962109962461), (15212672009579, 15212672009582), (15464460592928, 15464460592931),
  (15717467514726, 15717467514729), (15971684724745, 15971684724748), (16227104316027, 16227104316030), (16483718520761, 16483718520764),
  (16741519706330, 16741519706333), (17000500371514, 17000500371517), (17260653142832, 17260653142835), (17521970771028, 17521970771031),
  (17784446127693, 17784446127696), (18048072202006, 18048072202009), (18312842097602, 18312842097605), (18578749029550, 18578749029553),
  (18845786321443, 18845786321446), (19113947402593, 19113947402596), (19383225805324, 19383225805327), (19653615162359, 19653615162362),
  (19925109204305, 19925109204308), (20197701757213, 20197701757216), (20471386740231, 20471386740234), (20746158163334, 20746158163337),
  (21022010125129, 21022010125132), (21298936810734, 21298936810737), (21576932489722, 21576932489725), (21855991514144, 21855991514147),
  (22136108316601, 22136108316604), (22417277408387, 22417277408390), (22699493377691, 22699493377694), (22982750887852, 22982750887855),
  (23267044675667, 23267044675670), (23552369549759, 23552369549762), (23838720388988, 23838720388991), (24126092140910, 24126092140913),
  (24414479820290, 24414479820293), (24703878507649, 24703878507652), (24994283347864, 24994283347867), (25285689548802, 25285689548805),
  (25578092379995, 25578092379998), (25871487171360, 25871487171363), (26165869311945, 26165869311948), (26461234248718, 26461234248721),
  (26757577485389, 26757577485392)
]

def supportGridRelative541d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative541d160n64[i.val]!⟩

theorem supportGridValidRelative541d160n64 : supportGridRelative541d160n64.Valid (541/381:ℚ) (541/381:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0490_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_0_valid : cap_relativeHlawka330Band1Box0490_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_1_valid : cap_relativeHlawka330Band1Box0490_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_2_valid : cap_relativeHlawka330Band1Box0490_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_2) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_3_valid : cap_relativeHlawka330Band1Box0490_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_4_valid : cap_relativeHlawka330Band1Box0490_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_5_valid : cap_relativeHlawka330Band1Box0490_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_6_valid : cap_relativeHlawka330Band1Box0490_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_7_valid : cap_relativeHlawka330Band1Box0490_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9987131945587/10000000000000:ℚ),(1241647/100000000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_8_valid : cap_relativeHlawka330Band1Box0490_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9959336027027/10000000000000:ℚ),(10641/390625:ℚ),(211679/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_9_valid : cap_relativeHlawka330Band1Box0490_9.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_9) (p:=(27/8:ℚ)) (caps:=![⟨(2199172573/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0490_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0490_10_valid : cap_relativeHlawka330Band1Box0490_10.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0490_10) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0490 : ChartReplay 64 111 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 115297551152500607867111201079059791218349317127778235239081574877314863127376561907676875635311478827343323966251634707209937143798339004310225452582548341887798056821415195332159603521861541034373681217334206898131257756006819353319382394602232886961473387998578583763276391131689014319701163255575962638455077629829142202125398486337606627381381316661652744888675384380461246515760056287007935639579291155074640726135533306753144429144541185296386404242349762030765665340462985523871986781405397928752597775052411460285186475370384953766669036668543068861026132067515590843464837931787821581713396133323890316779000556868209261436864666272369895680051022747128728012212984840087214279566265120334801002801432463927790582424826643689790884720646630542504485798833978899333355551479454273423580850573275371312027335870242115731886364797813215702688915301833441773945819090709679313889450302588562838050881998806079662804212159703380592864811267430494038088365175514085713369867426595612221020029124185111150876460245408169495434445397100374446195255218948338876417367391300302691030949394372558233111699433231010884517768040503409933476007837110768956353947215615226716763142418123929251420914581949960393366465657480178594657801394405200377699816800106884879082807519433943514553013047745060556262893089268887199427207888844892654442077370030944536362258532305159021721331932951981652287195267847608970234159920508552026534791362782767495819617365551137299221887624008848984436531510360931866218596397288845774416958032020805041849731043662935358576756265146466152912764566498644153744027810165237121726728042541030746032413827160039519916991197332583391879235660916261359930220499457475320398731761836616417345193026269426797663574181007185058151719930138138968846741205460565590883443222465667751512443897477894983127535518433458750280535796051774702281288082927770163356191480639313818883952526818401356062927017723315592797408403088771411919953395687294531818504478203316035896538724958194336436217339095721589790543391228448368973143182431234872488410394944875344341767064046189563673742148110335216540540788225123132455275269563239606779866563338910382321541300604433955514938358840120857538035654972117531574721239985994573499712253546986647504812202231461595435658749885946829459199121743719445503122396390177078347811551416729879552807715326670033224914299169192456958467697383107945790170500650710251051157173313757704415058036827872674629924645378002731560364056988185736892563254295506514782614707905766443637428807005216869150684323729795186004136184441189293153862771280276792120294339674921945112912426001262971085610680974234810137524081362708417309069399504596325972434193087549042590402297154034294991925753228663888791885969227873885001965360185550498425602803423359410632377960945466311737885861252045089317829039355393363409770920476995424413277996952 j.val
  caps := ![cap_relativeHlawka330Band1Box0490_0,cap_relativeHlawka330Band1Box0490_1,cap_relativeHlawka330Band1Box0490_2,cap_relativeHlawka330Band1Box0490_3,cap_relativeHlawka330Band1Box0490_4,cap_relativeHlawka330Band1Box0490_5,cap_relativeHlawka330Band1Box0490_6,cap_relativeHlawka330Band1Box0490_7,cap_relativeHlawka330Band1Box0490_8,cap_relativeHlawka330Band1Box0490_9,cap_relativeHlawka330Band1Box0490_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0490_0 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783099708310436272907660254921026035148820903916833164775394098596855124355813534947265186523107966439435182945275658165177531695864774206969036302221244508446079661452029810947045255011710445087527873177931605554509214450117317073215636316303616 (-218951819135552327523227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_1 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3774084943501154043707319050632140004804688946340597799159818874349366730856430190456734964151417090318861593294313362406211187007891339905135262402045054114028454317310153754523861850328705036968897753821836162259598051798190070622876384427819136 (-87372031411876614915287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_2 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3780477928385608517740032064790672906624328812663067691346670742255794287723197744112207256530945553444872426564652725026996500906626212288941558085326329538481771336807781392241729753031414952093748607896355306750524347523177824207769171140227331 (-437600163184147242773227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_3 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783493798382192201477135649036916872743173853906757615769918470933324601630143859116901110635533501291570226653480676771659972172858484206877680577588945812702034962377372181033354580763626498057348576853305941814451763200770975642361196375912709 (-437949257748265789621489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_4 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3778555274145909251063922796421077839644324462332209944223624369804327349160806148270631422470550110044017786638243204490934879876418093588507696050734565294340408879758540105889051564728611020441797740799298847896044781306511089381351933855645826 (-854253130131437410949/196289062500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_5 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783441365909327823193523096508456830334494817192958487090375813514724026457449008433628079795290372775528482443377480281843980486520487841989387000033276632482326877468842522432559024149856804578443641559023547061394498772205447704362142766936325 (-17517727961168049980347/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_6 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3782222056957639802889930132463118646508131938972404711311747296790611226567787726755541925678208740581751289341195455453157400494068161159820157338923449278446342512365785284609813525930158349020840262120830348106465546902348009860370713890205957 (-109450511181656326953457/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_7 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3779134609993628529522885283159082487989149388628469663731672747568372529554665640799637104783167275654382513396336675788731423077441734002314875765798019599551173464525691508781901996504494778596720891154861974805834787971201831199419510244798594 (-437444669074625856670861/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_8 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3782731847498578705356819072158642576351727604611228930182228712259493861910199911503144351881233223171557580443143008481003572445557941683756295422132482549079714074320260206406883984880065725700230853139530928957318517466506515461759716778520832 (-109465263497220652135177/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_9 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783105152119094880340402106647712095020047881095713744022506487467502629761873616009473333791459271915229108253358895814060598622056675227053645991426055309739572565226301548250691074088397889774660015726487940730371186231786262547023692916273408 (-109476067832713037072677/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_10 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783016722787064997210562412139059741372403745565131416928337786623334551353764687782928811850465444596421138017469385458261834624435204284761748222852252039423596089457314409233601723401529387411939581199238796477783871491136827084002358824886400 (-87578806590355493318699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_11 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3781338050153587356114776214827705795511837747763655323008414505608082744305922406368486768333165367632546996668905449077262541292830521990404116302606332623202829177345680056651506637298817391316665840775594264694070387189021430128036887877554304 (-437699725883280521123227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_12 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3782320253888937114089898059895967135156528084308536194520431379605455000158240947359907628245535260377122798727363047289859419455951599454637804976371008550619547952772735774375561824176120520573692629079737837168750104189560917006110268482597121 (-437813416884146606803801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_13 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3782837207336004910408093316197134801136768834168260252712538348162315392001657397029362483610263775739025595267936746891731764421674165197641243823415702170864859258892688039107781495024424880984589788690850480949184343760059217855379437224669441 (-87574651163323775866199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_14 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783320169537623388524818728212022753908094260138060631396930720756413368055836935054508688830396206040978121781796336963439178402109722535777526949576558395052256507259504629750916066423631030802079940266754727205973221282312839138468530765639937 (-547411451619498947/125625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0490_15 : ReplayLeaf 111 11 := (decodeReplayLeaf 16 3783327306396821241144770336583057695667637151634174144858170081958228306409786252098227362037881037025949031321137910784778593363998402064158657971252650756763298253115895298375811669538143932259786771818532548961115162569554260169860945435725954 (-218964988042518440879981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0490 : ChartTree 111 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0490_0)
        (.leaf leaf_relativeHlawka330Band1Box0490_1))
      (.leaf leaf_relativeHlawka330Band1Box0490_2))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0490_3)
              (.leaf leaf_relativeHlawka330Band1Box0490_4))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0490_5)
                (.leaf leaf_relativeHlawka330Band1Box0490_6))
              (.leaf leaf_relativeHlawka330Band1Box0490_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0490_8)
            (.leaf leaf_relativeHlawka330Band1Box0490_9)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0490_10)
          (.leaf leaf_relativeHlawka330Band1Box0490_11)))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0490_12)
            (.leaf leaf_relativeHlawka330Band1Box0490_13))
          (.leaf leaf_relativeHlawka330Band1Box0490_14))
        (.leaf leaf_relativeHlawka330Band1Box0490_15)))

private def supportIndex_relativeHlawka330Band1Box0490 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0490_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0490.support (supportIndex_relativeHlawka330Band1Box0490 0 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0490_through111 : ∀ j : Fin 47, ((model_relativeHlawka330Band1Box0490.support (supportIndex_relativeHlawka330Band1Box0490 64 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0490 : ∀ j, ((model_relativeHlawka330Band1Box0490.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0490 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0490_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0490 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0490_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0490_0_valid : leaf_relativeHlawka330Band1Box0490_0.Valid model_relativeHlawka330Band1Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0490_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_1_valid : leaf_relativeHlawka330Band1Box0490_1.Valid model_relativeHlawka330Band1Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0490_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_2_valid : leaf_relativeHlawka330Band1Box0490_2.Valid model_relativeHlawka330Band1Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0490_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_3_valid : leaf_relativeHlawka330Band1Box0490_3.Valid model_relativeHlawka330Band1Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0490_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_4_valid : leaf_relativeHlawka330Band1Box0490_4.Valid model_relativeHlawka330Band1Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0490_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_5_valid : leaf_relativeHlawka330Band1Box0490_5.Valid model_relativeHlawka330Band1Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0490_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_6_valid : leaf_relativeHlawka330Band1Box0490_6.Valid model_relativeHlawka330Band1Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0490_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_7_valid : leaf_relativeHlawka330Band1Box0490_7.Valid model_relativeHlawka330Band1Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0490_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_8_valid : leaf_relativeHlawka330Band1Box0490_8.Valid model_relativeHlawka330Band1Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0490_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_9_valid : leaf_relativeHlawka330Band1Box0490_9.Valid model_relativeHlawka330Band1Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0490_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_10_valid : leaf_relativeHlawka330Band1Box0490_10.Valid model_relativeHlawka330Band1Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0490_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_11_valid : leaf_relativeHlawka330Band1Box0490_11.Valid model_relativeHlawka330Band1Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0490_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_12_valid : leaf_relativeHlawka330Band1Box0490_12.Valid model_relativeHlawka330Band1Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0490_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_13_valid : leaf_relativeHlawka330Band1Box0490_13.Valid model_relativeHlawka330Band1Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0490_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_14_valid : leaf_relativeHlawka330Band1Box0490_14.Valid model_relativeHlawka330Band1Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0490_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0490_15_valid : leaf_relativeHlawka330Band1Box0490_15.Valid model_relativeHlawka330Band1Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0490_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0490 : tree_relativeHlawka330Band1Box0490.Valid model_relativeHlawka330Band1Box0490 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0490_0_valid,leaf_relativeHlawka330Band1Box0490_1_valid⟩,leaf_relativeHlawka330Band1Box0490_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0490_3_valid,leaf_relativeHlawka330Band1Box0490_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0490_5_valid,leaf_relativeHlawka330Band1Box0490_6_valid⟩,leaf_relativeHlawka330Band1Box0490_7_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0490_8_valid,leaf_relativeHlawka330Band1Box0490_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0490_10_valid,leaf_relativeHlawka330Band1Box0490_11_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0490_12_valid,leaf_relativeHlawka330Band1Box0490_13_valid⟩,leaf_relativeHlawka330Band1Box0490_14_valid⟩,leaf_relativeHlawka330Band1Box0490_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0490 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0490.orders model_relativeHlawka330Band1Box0490.signs := by
    simpa only [model_relativeHlawka330Band1Box0490,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0490.orders model_relativeHlawka330Band1Box0490.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0490.orders model_relativeHlawka330Band1Box0490.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0490.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0490_0_valid
    · exact cap_relativeHlawka330Band1Box0490_1_valid
    · exact cap_relativeHlawka330Band1Box0490_2_valid
    · exact cap_relativeHlawka330Band1Box0490_3_valid
    · exact cap_relativeHlawka330Band1Box0490_4_valid
    · exact cap_relativeHlawka330Band1Box0490_5_valid
    · exact cap_relativeHlawka330Band1Box0490_6_valid
    · exact cap_relativeHlawka330Band1Box0490_7_valid
    · exact cap_relativeHlawka330Band1Box0490_8_valid
    · exact cap_relativeHlawka330Band1Box0490_9_valid
    · exact cap_relativeHlawka330Band1Box0490_10_valid
  have hExtra : model_relativeHlawka330Band1Box0490.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0490.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0490,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0490.signs i (model_relativeHlawka330Band1Box0490.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0490 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0490,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0490 valid_relativeHlawka330Band1Box0490
private def model_relativeHlawka330Band1Box0491 : ChartReplay 64 97 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 846460371592386064115643575695205805264626078462911318405906661430755324616883217804866968722564355543033298726342980239648223241274541315389602452150569243722034641295461572948184533532502127647537729420319406074365171723025968909731374550079450435024083834023551689343645046595932375993541465856728542401052074452422041986224687616691348506427170634033142888521810227029727645418680755823732797548619761748165203814236086380583431670027513269687992850295569283387785948561071880832174685263290286107474501376414881013507801148451835422555416551734365300552882314663990909722949005514834291517201505128672527897517043147006046367702056009051309770651431183493851726474160316906412651687394405822625682537180452202070833372779298443890073952961536179313356012741800244203551565355934420513286259764132228304782669322543427041834451954032565063319282215805042618336401830362071283905997185039453244313283977289932221597181138076729564001854719587762710580479356293463648967955083725635653809326369686525108815253021937584548818674440441086059624040356831093430326527323017266537049636528577864498746846467672162323827709304992423181003202364241422204947407510451653931124442770241447692782892860109323077399530920471801288205097935547627454490118932796536811300070397945577421753668113595415098216727358848817445355407809135089650281355276795111039707504296466717162506733684186811895373684956775147834025680218669768183464049778468127393091729452233161266066306847979851742805103164127256971266904326334234771648721492834895171085488957310549999820479797049871070491241617301734416358364257469907515337060076877091681869250692877484967071994030061111560118132931371639309467631610630064455322629654946514554738703705510117399185529097135926683132137163402748783683920165700418486230485545735415696770072807918466709623459143211662978295060259189238323972337436578721821616312941463541719239212045144297583038459369797584345664966857867746496645393506429595445227588864539769893756630006242466299933611323782995338322166033870661957712476732729779053465490227763282671587381460829109164328840374637224898555518261713225553801367981576895129085097207785481898635441573332710293292599685733735482687040634908704323939895993877052344284811180077352000760780624391312297484371245155142648636793628847255410455364412664051028533162128527210790976502436635589856644720333356074732416777523500464902511207858432212157222066135381140670635128990516251175313083808926014954650843285312169561841554594016865223463745894808 j.val
  caps := ![cap_relativeHlawka330Band1Box0490_0,cap_relativeHlawka330Band1Box0490_5,cap_relativeHlawka330Band1Box0490_6,cap_relativeHlawka330Band1Box0490_1,cap_relativeHlawka330Band1Box0490_10,cap_relativeHlawka330Band1Box0490_4,cap_relativeHlawka330Band1Box0490_2,cap_relativeHlawka330Band1Box0490_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0491_0 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3782932591198712734998798076240848012964987498118041664648715475752187848745497721626859490056989458188341693519036570651043339240625652890205615686573349483775569913853261739621426582937726751757127203430484555592768057959793693498041868370972801 (-437884291815887426404429/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_1 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3782975516541624095005669992269042836162088168067676656304726380969622275386951929216939610997361900231409193950571887263471535929063041888936312003155967715181223813176515142640241645942735471736806668799558838359588707743396950515045236699369601 (-218944632767532080431757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_2 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3783062539339359288131353461431455929086059437526672216934481291995428756987779095919188828899362932292927971579316905831526545762351749980261860547245819281865836813582366129452471044427931307637826151458317995429964626942049963399055044238966913 (-87579867715148077585823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_3 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3783110231270713550286999196928634126404780794270744934288428183612902474221554583806986446304303966832343169455951529819229051434850857004794023766360400046443804637043032653385031516916456057705989423711242390047996921123295144911729401880883329 (-218952430729154070556757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_4 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3782870417173512652886337317726243906082735616362191802779395800123335011148792225013424456406804173547368268398111365800960634703949457029576043072947796200903196836080853528482812245136810860848515210225244363676586901045391425838030283312377987 (-87575419547239570045823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_5 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3783014873454937356351698538479181604902107250770302935325999271609365740190482778604485692624264535114746953370543328452953608992202607424964430968226292713403887637335847627641257827709829586422126237797461992989708023321898001186465948141408384 (-218946911211464201790287/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_6 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3783389532515884639308438321488594630937568765253504673369692712601517295958816537476445573224324623565786815928473107348218386937120100102191762278421632271564423494869551852569645813131926876837893513060189257303212243279814885559122603745423620 (-109484297246387585572207/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_7 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3781824320315491404091732545464667791621295702964132907990925126554869640206954584050398902124885723309251519825540373027439047068847678001362435694129860583582886299836299964575609472698637266374460690145773619654087283990748406484032240729141508 (-437756006184731035273369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_8 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3782040171235824220859138907402537222845839431118864088713705068468092968350443343221036636026987911003203717886906316637295600109145165252030748676309720526373485247260203142878923159124868026243175264292512935859474505729417430893547624378872068 (-54722624638071142013471/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_9 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3782614740495101521835502691051062108970771679553939984292728993216409462034006507568455519495850075509139647648730412596239208767915964547319401707574388423351552043072664541065481723473211147609410934420473405092170555676823013832020543010070657 (-87569500733012967105287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_10 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3783326551035811251583591518388457442413116519826404097557673877101139952128829706373143619292918967616425242394095896357260977352982612287959000400761246542268625155475051616422135021594122979717524768599716842850072900103400947536651024617386246 (-437929895690676119233189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0491_11 : ReplayLeaf 97 8 := (decodeReplayLeaf 16 3775915573932293360087468388513668056670523011064155147144040208105370034490635072377539220199426031557815217045282626542720791842772847760275096239079454568993201639172784479114921238424736155351585550977490019762689386001477599253887382896193799 (-87414412133004417705287/20100000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0491 : ChartTree 97 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0491_0)
            (.leaf leaf_relativeHlawka330Band1Box0491_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0491_2)
            (.leaf leaf_relativeHlawka330Band1Box0491_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0491_4)
            (.leaf leaf_relativeHlawka330Band1Box0491_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0491_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0491_7)
              (.leaf leaf_relativeHlawka330Band1Box0491_8)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0491_9)
        (.leaf leaf_relativeHlawka330Band1Box0491_10)))
    (.leaf leaf_relativeHlawka330Band1Box0491_11)

private def supportIndex_relativeHlawka330Band1Box0491 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0491_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0491.support (supportIndex_relativeHlawka330Band1Box0491 0 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0491_through97 : ∀ j : Fin 33, ((model_relativeHlawka330Band1Box0491.support (supportIndex_relativeHlawka330Band1Box0491 64 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0491 : ∀ j, ((model_relativeHlawka330Band1Box0491.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0491 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0491_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0491 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0491_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0491_0_valid : leaf_relativeHlawka330Band1Box0491_0.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0491_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_1_valid : leaf_relativeHlawka330Band1Box0491_1.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0491_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_2_valid : leaf_relativeHlawka330Band1Box0491_2.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0491_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_3_valid : leaf_relativeHlawka330Band1Box0491_3.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0491_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_4_valid : leaf_relativeHlawka330Band1Box0491_4.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0491_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_5_valid : leaf_relativeHlawka330Band1Box0491_5.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0491_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_6_valid : leaf_relativeHlawka330Band1Box0491_6.Valid model_relativeHlawka330Band1Box0491 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0491_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_7_valid : leaf_relativeHlawka330Band1Box0491_7.Valid model_relativeHlawka330Band1Box0491 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0491_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_8_valid : leaf_relativeHlawka330Band1Box0491_8.Valid model_relativeHlawka330Band1Box0491 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0491_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_9_valid : leaf_relativeHlawka330Band1Box0491_9.Valid model_relativeHlawka330Band1Box0491 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0491_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_10_valid : leaf_relativeHlawka330Band1Box0491_10.Valid model_relativeHlawka330Band1Box0491 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0491_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0491_11_valid : leaf_relativeHlawka330Band1Box0491_11.Valid model_relativeHlawka330Band1Box0491 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0491) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0491_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0491 : tree_relativeHlawka330Band1Box0491.Valid model_relativeHlawka330Band1Box0491 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0491_0_valid,leaf_relativeHlawka330Band1Box0491_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0491_2_valid,leaf_relativeHlawka330Band1Box0491_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0491_4_valid,leaf_relativeHlawka330Band1Box0491_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0491_6_valid,⟨leaf_relativeHlawka330Band1Box0491_7_valid,leaf_relativeHlawka330Band1Box0491_8_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0491_9_valid,leaf_relativeHlawka330Band1Box0491_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0491_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0491 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0491.orders model_relativeHlawka330Band1Box0491.signs := by
    simpa only [model_relativeHlawka330Band1Box0491,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0491.orders model_relativeHlawka330Band1Box0491.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0491.orders model_relativeHlawka330Band1Box0491.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0491.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0490_0_valid
    · exact cap_relativeHlawka330Band1Box0490_5_valid
    · exact cap_relativeHlawka330Band1Box0490_6_valid
    · exact cap_relativeHlawka330Band1Box0490_1_valid
    · exact cap_relativeHlawka330Band1Box0490_10_valid
    · exact cap_relativeHlawka330Band1Box0490_4_valid
    · exact cap_relativeHlawka330Band1Box0490_2_valid
    · exact cap_relativeHlawka330Band1Box0490_3_valid
  have hExtra : model_relativeHlawka330Band1Box0491.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0491.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0491,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0491.signs i (model_relativeHlawka330Band1Box0491.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0491 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0491,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0491 valid_relativeHlawka330Band1Box0491
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(541/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0490 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0491 p ha hb X h he ht

#print axioms solution
