-- Prove2me | solution 1 for Hlawka330.b0r84
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:53:51.231347+00:00
-- url     : https://prove2.me/submissions/e1e93525-b1a7-4562-86b5-80556fba3360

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

def gridExponentsRelative107d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223657516902, 10223657516905), (10448788019524, 10448788019527), (10675378669788, 10675378669791),
  (10903416932089, 10903416932092), (11132890561808, 11132890561811), (11363787594422, 11363787594425), (11596096335179, 11596096335182),
  (11829805349284, 11829805349287), (12064903452582, 12064903452585), (12301379702698, 12301379702701), (12539223390597, 12539223390600),
  (12778424032560, 12778424032563), (13018971362529, 13018971362532), (13260855324815, 13260855324818), (13504066067133, 13504066067136),
  (13748593933962, 13748593933965), (13994429460196, 13994429460199), (14241563365078, 14241563365081), (14489986546399, 14489986546402),
  (14739690074949, 14739690074952), (14990665189201, 14990665189204), (15242903290221, 15242903290224), (15496395936794, 15496395936797),
  (15751134840742, 15751134840745), (16007111862442, 16007111862445), (16264319006514, 16264319006517), (16522748417694, 16522748417697),
  (16782392376858, 16782392376861), (17043243297203, 17043243297206), (17305293720582, 17305293720585), (17568536313968, 17568536313971),
  (17832963866061, 17832963866064), (18098569284018, 18098569284021), (18365345590298, 18365345590301), (18633285919633, 18633285919636),
  (18902383516101, 18902383516104), (19172631730306, 19172631730309), (19444024016657, 19444024016660), (19716553930746, 19716553930749),
  (19990215126812, 19990215126815), (20265001355296, 20265001355299), (20540906460478, 20540906460481), (20817924378195, 20817924378198),
  (21096049133634, 21096049133637), (21375274839200, 21375274839203), (21655595692448, 21655595692451), (21937005974094, 21937005974097),
  (22219500046078, 22219500046081), (22503072349696, 22503072349699), (22787717403788, 22787717403791), (23073429802988, 23073429802991),
  (23360204216019, 23360204216022), (23648035384053, 23648035384056), (23936918119106, 23936918119109), (24226847302500, 24226847302503),
  (24517817883353, 24517817883356), (24809824877128, 24809824877131), (25102863364217, 25102863364220), (25396928488569, 25396928488572),
  (25692015456359, 25692015456362), (25988119534693, 25988119534696), (26285236050354, 26285236050357), (26583360388577, 26583360388580),
  (26882487991867, 26882487991870)
]

def supportGridRelative107d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative107d32n64[i.val]!⟩

theorem supportGridValidRelative107d32n64 : supportGridRelative107d32n64.Valid (107/75:ℚ) (107/75:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (267/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (461649685477/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1589923483957/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2461649685477/2000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2461649685477/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(267/80:ℚ)) ⟨2461649685477, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6949085955671/5000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6949085955671/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(267/80:ℚ)) ⟨6949085955671, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (267/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118694827/97900000:ℚ),(430460037/195800000:ℚ),(22401/31250:ℚ),(461649685477/2000000000000:ℚ),(1589923483957/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0840_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_0_valid : cap_relativeHlawka330Band0Box0840_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_1_valid : cap_relativeHlawka330Band0Box0840_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_2_valid : cap_relativeHlawka330Band0Box0840_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_2) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1052917/50000000:ℚ),(1168121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_3_valid : cap_relativeHlawka330Band0Box0840_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_3) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_4_valid : cap_relativeHlawka330Band0Box0840_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_4) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_5_valid : cap_relativeHlawka330Band0Box0840_5.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_5) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_6_valid : cap_relativeHlawka330Band0Box0840_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_6) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9986277045219/10000000000000:ℚ),(1329821/100000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_7_valid : cap_relativeHlawka330Band0Box0840_7.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_7) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(9366595257/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9366595257/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4978588267259/5000000000000:ℚ),(360231/12500000:ℚ),(115689/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_8_valid : cap_relativeHlawka330Band0Box0840_8.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_8) (p:=(267/80:ℚ)) (caps:=![⟨(9366595257/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9366595257/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_9 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(45913/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_9_valid : cap_relativeHlawka330Band0Box0840_9.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_9) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(199953482099/200000000000:ℚ),(52257/12500000:ℚ),(231969/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_10_valid : cap_relativeHlawka330Band0Box0840_10.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_10) (p:=(267/80:ℚ)) (caps:=![⟨(957744261/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9953187271427/10000000000000:ℚ),(420883/20000000:ℚ),(420883/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_11_valid : cap_relativeHlawka330Band0Box0840_11.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_11) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0840_12 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0840_12_valid : cap_relativeHlawka330Band0Box0840_12.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0840_12) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0840 : ChartReplay 64 129 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 1118587502740339667047652653133810381208557110005173210194192381398324773587517774169324090972914112399460525024955299829263686690949086893001940447372104865016835182581906475662393520917605764012359159645222822223774174985123051116218102922709769087652210362603110338680154866568473685819195568798227018270952033472228667908839611442957970003263124620189389187452733327214945968166086621905170465325649697027718911891168716803254300089619389713804964824016076258782725319423992105404821794673168795003902359686015513151686655321377127668623045983673047607085483743017111537355567302067870628293740993932013717451764539110339687431974443359251988261988588848991420089021799776877783672571085334590324137459660946944021098742576897026205765291383984908608517762590176174346890179995908953691437027030527654898563388499106521113954164670329144596362884102246005101962908150295038834426351356327357222500022150065669589323965930143426950227125423709918498836850643905417932724560740736329138285738631638833553012053439712980870314102025255314781797597286023750330759757684426190906665533672571067813676862022449341359654709282332068103671794371314627310057966643337479640472504335028383026416480527159053724503333846168468642833605479431238987797375927995915670203417927739100980434730967954435382950864168053592156756669693655045014813332568310019920619033646159745819171944475034100357565184955870037376520066264826055319950984347678419905843168768549349410240773393498557314917276774739423007229519314628408783565858673393341293572284327063918452635419860066436092348744506020833766426086329389645507834170984951187744555202036899230243676896983101738672959290935345362701639981580532241104119354916412692730334141309625238690940667879860969074131450118118275403764573875246492166344275867345656107049449682829559473368598333342489666913802859541415666829457964633504406381138018172563478029172070364137150697512855050266110994086508379078887862362295075997078738819121106283022837821222647518013912157104242679023918123534692450688524893212417137235932387295060209345220631218638938645458067677881286973870722492325078795010556139310662261412109069877825294804756162857273371250641104980935100352070923929471851405850226281997097404796940940978048998481152016593965140808960841559901372841390305842100116182305642266457535350904908077361092257042665504910648550781261271882559657542196063431228054815990944403539638368185406547355352888058702909255812182319546382731188252509834138030979469411196629595236676650043177430657721410089216348086558373469546525167567350043335793136764155025091161473344688259052428250409205867664503150230162018949173170716290851203836043023674017477228229405402370481606379991584229878979492440704043569829622163431304985399664533427694224705566568370620433002865357593747893016741126540332749528272691366773186664418985663704511019119806471631778801743951767027494233192720087981923224972944624029382050320438873675847297143000857725688242778289262525401362910556551573902466265549107233914903073246442281182261660901308610314155181026559117645147131010429951730585392532557412198154955340213116297793176190469413723206558671958141221057424159685075809268294061299886912186811518296726880049254570585632506020755147137226546237609637345305003506022745626630849941479069091819949636432678885006273488165051015 j.val
  caps := ![cap_relativeHlawka330Band0Box0840_0,cap_relativeHlawka330Band0Box0840_1,cap_relativeHlawka330Band0Box0840_2,cap_relativeHlawka330Band0Box0840_3,cap_relativeHlawka330Band0Box0840_4,cap_relativeHlawka330Band0Box0840_5,cap_relativeHlawka330Band0Box0840_6,cap_relativeHlawka330Band0Box0840_7,cap_relativeHlawka330Band0Box0840_8,cap_relativeHlawka330Band0Box0840_9,cap_relativeHlawka330Band0Box0840_10,cap_relativeHlawka330Band0Box0840_11,cap_relativeHlawka330Band0Box0840_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0840_0 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710012435613444818599580505912711785790357624668909598635211160256405088176906381093816168610747381194693502492204102882919211210489670501158009278169982287396805910660361012013101886528562263705578422474917593820248712693976316098028196819329280 (-104583403599804815894847/24475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_1 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3709730633862861091818831201273477695920541261903638957747024701379636072331573823537661828785553237159531901103434560587441212423528702573925857120655734890913588564120137798700839687944860376477714237831765360927159595597858132194950256692257024 (-1045754596154908376039313/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_2 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3693146682888867618291960700049200095242913983923820106128208919952080093063624615031503048185303960650622264615660301137625635647178757479743539163063488766478100448235915806055733603294599308361027484807217933653707510776527279280617436121616512 (-1041079677588885192310799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_3 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3708871059080441215631789825812668384774603045964296659130155960699964584717294645899826240654144842373546195156539458015491029751576795003268087504111235289465238906400742704461932813062056668607163759513827661025425177315041490067659224595521797 (-1045512292075674304019357/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_4 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711136152326972750132533496274622760797928842804023474751927749840280639878005266228235021039996552503009928557055415774168009539498057850246984500988791745931693148343785466473548748608193253370175486469379520311374485226198470498638457262530817 (-1046150823335612481771657/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_5 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3709144447672189257085445404962024243312923903132389040343527260151301783803450995298551100393179356977371638463835309399274326822756553607361966434628406741947666740716732733139908349689497911766700289423858306477250927108729522883671279692636417 (-104558935752274583621031/24475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_6 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3707679776626917302618413398856834666795068071682371954954545634834323254024611402604212803927953029625149816859508575555580647995255411578070216803855762441777779864692966284174655629428267313125091160515462958204348890137049062796015027795771520 (-1045176465506735154781429/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_7 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711005995810874796206613907255645291003432983958496227188586226229635921862432923735854780215679360070600416500429611293493695478877843460207105167399405945014286599426994220702808622026513215712519731297268886439553370155059505132186099611631745 (-261528525567644657007111/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_8 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711102577832426347441166291642509031741843704855887878682672511360660803717874905722509706610080346344467734526487587159110573839888182890541742706516804660517048240291264006349746801929387939815911758274287651012777906609307861121642761045631242 (-1046141342761353857794379/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_9 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3709187086498855710596539933780861305762407403212837708161688900853985303114927477996443338440466371383605223310406631602167471165147328456757704087734162119192481969109940655207214787757254527538709159650626981369228817956083850400270241720656129 (-1045601374922464289243929/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_10 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710077136190988508151410874900302595592413660431408910475487005017788440160245503870376314504610171992180047614836136516223658454438301600803820615099441162016233074148396115385441258459818803264139567192702647972666678064487626166522344295850241 (-1045852277106638348226153/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_11 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3708585141914700348407395271590616774312990518552776726192210346543356384612167827518758150970531784456049833062269046138945587486680862321116761366527083960285869125506674434027307324187106727762154163470064203848332260680968826034199758557540480 (-1045431693422272841269287/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_12 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710625632471955878931031837932917884654662511379045146951855893191092803845110374281937705796459923348310226432796130737432664503644463538856717042109289701524544158093817519173746992882697666110109198111929041375922887353621100513970240223404292 (-209201379384370347507777/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_13 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710981042850614791944364177554109718109281134057465988044728165897360782820623412972245559508796903844761901786705138562689069599570105398105989848825941935284404258654027650072417774888441484656504020073293528057131704330532675173030309492121860 (-130763388802299495469341/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_14 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711083615666382954211722277886713838213344495501976426035519414952600180502506729002986830811027232920415222813719565427387665734953292466843712537393805696899445492951898833697736212349003761017690444400563671043423886110807932427242920170365058 (-209227198952620752054417/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_15 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710169811172832749056389162742391403215833603854226007866706198076635770058052785498191231722230231243223338314570590810450713415010713375805117533866461789621430004631689349010821597138182001091419369304475390979318371797345012095004619889139968 (-10458784176890267182293/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_16 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3710677804475507158589334133834811241139899787288684418488720351227298665557524865514407045576534989072259586840140092714035505576616651083548418189780834289728702699671709606281274158273240342600237993535252869269742974168922462133586418895905024 (-1046021598271950093698299/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_17 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711173373391912613788300182728466202360586207799595743406950837563876763270216298488270691382940294293539751107188805793170220706052919935918582137212870545077627169968967776740770291649322487336610904643568155337407591905288205171335851664433408 (-130770161919134124983457/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0840_18 : ReplayLeaf 129 13 := (decodeReplayLeaf 16 3711160141550773017354413198945724128222511895994251411232434528480399148942468779545335175196510281072671384963020512086905151717347739595837843196564428756304682347648917375780650899829076215350010284876412315698773171549541429991420005045735552 (-1046157564796409107708071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0840 : ChartTree 129 13 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0840_0)
          (.leaf leaf_relativeHlawka330Band0Box0840_1))
        (.leaf leaf_relativeHlawka330Band0Box0840_2))
      (.leaf leaf_relativeHlawka330Band0Box0840_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0840_4)
                (.leaf leaf_relativeHlawka330Band0Box0840_5))
              (.leaf leaf_relativeHlawka330Band0Box0840_6))
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0840_7)
                    (.leaf leaf_relativeHlawka330Band0Box0840_8))
                  (.leaf leaf_relativeHlawka330Band0Box0840_9))
                (.leaf leaf_relativeHlawka330Band0Box0840_10))
              (.leaf leaf_relativeHlawka330Band0Box0840_11)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0840_12)
            (.leaf leaf_relativeHlawka330Band0Box0840_13)))
        (.leaf leaf_relativeHlawka330Band0Box0840_14))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0840_15)
            (.leaf leaf_relativeHlawka330Band0Box0840_16))
          (.leaf leaf_relativeHlawka330Band0Box0840_17))
        (.leaf leaf_relativeHlawka330Band0Box0840_18)))

private def supportIndex_relativeHlawka330Band0Box0840 {n : ℕ} (start : ℕ) (h : start+n≤129)
    (j : Fin n) : Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0840_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0840.support (supportIndex_relativeHlawka330Band0Box0840 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0840_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0840.support (supportIndex_relativeHlawka330Band0Box0840 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0840_through129 : ∀ j : Fin 1, ((model_relativeHlawka330Band0Box0840.support (supportIndex_relativeHlawka330Band0Box0840 128 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0840 : ∀ j, ((model_relativeHlawka330Band0Box0840.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0840 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0840_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0840 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0840_through128 a
    rwa [hEq] at hValid
  by_cases ht129 : j.val<129
  · let a : Fin 1 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0840 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0840_through129 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0840_0_valid : leaf_relativeHlawka330Band0Box0840_0.Valid model_relativeHlawka330Band0Box0840 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0840_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_1_valid : leaf_relativeHlawka330Band0Box0840_1.Valid model_relativeHlawka330Band0Box0840 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0840_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_2_valid : leaf_relativeHlawka330Band0Box0840_2.Valid model_relativeHlawka330Band0Box0840 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0840_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_3_valid : leaf_relativeHlawka330Band0Box0840_3.Valid model_relativeHlawka330Band0Box0840 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0840_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_4_valid : leaf_relativeHlawka330Band0Box0840_4.Valid model_relativeHlawka330Band0Box0840 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0840_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_5_valid : leaf_relativeHlawka330Band0Box0840_5.Valid model_relativeHlawka330Band0Box0840 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0840_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_6_valid : leaf_relativeHlawka330Band0Box0840_6.Valid model_relativeHlawka330Band0Box0840 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0840_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_7_valid : leaf_relativeHlawka330Band0Box0840_7.Valid model_relativeHlawka330Band0Box0840 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0840_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_8_valid : leaf_relativeHlawka330Band0Box0840_8.Valid model_relativeHlawka330Band0Box0840 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0840_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_9_valid : leaf_relativeHlawka330Band0Box0840_9.Valid model_relativeHlawka330Band0Box0840 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0840_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_10_valid : leaf_relativeHlawka330Band0Box0840_10.Valid model_relativeHlawka330Band0Box0840 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0840_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_11_valid : leaf_relativeHlawka330Band0Box0840_11.Valid model_relativeHlawka330Band0Box0840 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0840_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_12_valid : leaf_relativeHlawka330Band0Box0840_12.Valid model_relativeHlawka330Band0Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0840_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_13_valid : leaf_relativeHlawka330Band0Box0840_13.Valid model_relativeHlawka330Band0Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0840_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_14_valid : leaf_relativeHlawka330Band0Box0840_14.Valid model_relativeHlawka330Band0Box0840 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0840_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_15_valid : leaf_relativeHlawka330Band0Box0840_15.Valid model_relativeHlawka330Band0Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0840_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_16_valid : leaf_relativeHlawka330Band0Box0840_16.Valid model_relativeHlawka330Band0Box0840 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0840_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_17_valid : leaf_relativeHlawka330Band0Box0840_17.Valid model_relativeHlawka330Band0Box0840 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0840_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0840_18_valid : leaf_relativeHlawka330Band0Box0840_18.Valid model_relativeHlawka330Band0Box0840 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0840) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0840_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0840 : tree_relativeHlawka330Band0Box0840.Valid model_relativeHlawka330Band0Box0840 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0840_0_valid,leaf_relativeHlawka330Band0Box0840_1_valid⟩,leaf_relativeHlawka330Band0Box0840_2_valid⟩,leaf_relativeHlawka330Band0Box0840_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0840_4_valid,leaf_relativeHlawka330Band0Box0840_5_valid⟩,leaf_relativeHlawka330Band0Box0840_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0840_7_valid,leaf_relativeHlawka330Band0Box0840_8_valid⟩,leaf_relativeHlawka330Band0Box0840_9_valid⟩,leaf_relativeHlawka330Band0Box0840_10_valid⟩,leaf_relativeHlawka330Band0Box0840_11_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0840_12_valid,leaf_relativeHlawka330Band0Box0840_13_valid⟩⟩,leaf_relativeHlawka330Band0Box0840_14_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0840_15_valid,leaf_relativeHlawka330Band0Box0840_16_valid⟩,leaf_relativeHlawka330Band0Box0840_17_valid⟩,leaf_relativeHlawka330Band0Box0840_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0840 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0840.orders model_relativeHlawka330Band0Box0840.signs := by
    simpa only [model_relativeHlawka330Band0Box0840,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0840.orders model_relativeHlawka330Band0Box0840.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0840.orders model_relativeHlawka330Band0Box0840.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0840.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0840_0_valid
    · exact cap_relativeHlawka330Band0Box0840_1_valid
    · exact cap_relativeHlawka330Band0Box0840_2_valid
    · exact cap_relativeHlawka330Band0Box0840_3_valid
    · exact cap_relativeHlawka330Band0Box0840_4_valid
    · exact cap_relativeHlawka330Band0Box0840_5_valid
    · exact cap_relativeHlawka330Band0Box0840_6_valid
    · exact cap_relativeHlawka330Band0Box0840_7_valid
    · exact cap_relativeHlawka330Band0Box0840_8_valid
    · exact cap_relativeHlawka330Band0Box0840_9_valid
    · exact cap_relativeHlawka330Band0Box0840_10_valid
    · exact cap_relativeHlawka330Band0Box0840_11_valid
    · exact cap_relativeHlawka330Band0Box0840_12_valid
  have hExtra : model_relativeHlawka330Band0Box0840.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0840.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0840,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0840.signs i (model_relativeHlawka330Band0Box0840.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0840 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0840,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0840 valid_relativeHlawka330Band0Box0840
private def model_relativeHlawka330Band0Box0841 : ChartReplay 64 121 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 1904353084227904919244834294077691016759127316385649202098719550721664515933389928240591671756603486998185221455283422841784899990932950279250435423981781266397930933784286483749374723357201719272936360124557597343658251201383112580815240635554950117887966625458795381276752275383888750978771207593041058199849083627806575044697697118868695688294642307641233104349008267685928438005335557901156739175111911676094113693943602784979534513721363788522988136655896326890970483456128825050439125525285522223364394999397560319051071815021695000532943108030376513582058227173313021747760995956472559211915249959980216154261265312502676233321071394881526674243472207268690248358387849400359194726653037578566959235745557040385858858059648696499544774688513896570539950975710935892325880034162509039023352575168200358855484386558876582016803156896403338161012777574712612714308369934845072130043321470347005716480859791421767763621653748479619521921564291597125892920452370872207148105486654304279552325555557569967256170173883978662702393714112633969125433838287947090295110895752446483996379893598068418841770470843238997121979668990464187654169414016086637941110931564272193839833158540486275905323300643843513260560105143976127194568643583863321152220422680610465498634577821675529889143964465392219122035253047078485465549697284150351168920907448705284111460571091876072618616823632029579763226232550473337218222333532268264547819032507515435491403094980945445058517280453257655419822002923238976125985974615760030569384691702558026811726698513103535788350006537324060587300019364973000650298623712201155681146314451813700245110160050159853628297094931416468294928047813824367615933795830860676020588527630382797095687602990569986353277233218318868183372153371978866107067113354944719472796334771869445083602262906219249000896850335604435871017070828382821869319631644735623121854655559534490408069417318159418406776904306498330686754743883662955564309365990233446378335825751524113853101759990952117111124105168201003389391898464352012576872435706700477199186900490508809954631826739632687898279785567555215085384913741764894345710203902932491039906281244368461158790371909755355035668575908508668664333605234303430627058921393496288644359368719493152531544614341435688569578344275770386682484996631420038255139360439759210378350190976446734701005221042409452583947295312078052992157160854369360333667044193927562031482730269038933914809739117108357433588114160456373895977338319737673635040499625296311174784881865919698392609167902041804266882822680557135196609981669921460392911648472358056661460675190397106759251380736753100827463834349195333764869432067653883293779619313950522879395147710424893874322767462898580615225391393603665269612414151866316276937059046927105483518211689044779027130691585048261268370378792861407636100112189429237473279903082399502715680382152264806920232365161629506162361425075685467879439520295422480251062102298210448660482322432030229411274440560397409156669312913696700794371280749613632648857974134337399087835835288341421390916362883744546607871238110465441349652069500262549633091017730031095267 j.val
  caps := ![cap_relativeHlawka330Band0Box0840_4,cap_relativeHlawka330Band0Box0840_1,cap_relativeHlawka330Band0Box0840_2,cap_relativeHlawka330Band0Box0840_6,cap_relativeHlawka330Band0Box0840_5,cap_relativeHlawka330Band0Box0840_12,cap_relativeHlawka330Band0Box0840_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0841_0 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711102708067082866893628554859742975496098362071904637110280904667982538370136595606693585225373921591463681401357904663705352224380706460291176688756497916964018111661443812451181577729943766561841650500194499277796538231371706310314060768067715 (-261535344074645327826543/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_1 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711090752525580212112484375593071905984078969890590648344103740453929501808988639045597575309952283011257723253931380480305729278267367403944106849771785076737941580473288785787409617053282299772869485354396934107333609098441952739334638607646851 (-1046137991151558438338457/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_2 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711197154240261424770866108054358568576442922965777850839537111255696439992097953863784501380137633360408464479868995283704443975357681229127136521431677356973847518692010569397918636850524419720864584415495690962059174871462321921936717516374147 (-1046168001120055200797871/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_3 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711207130214979244581433830917212215049968106317557684833871064484776252321110108471720024225023610686963788370398861509842596835500638032255180653943835263318519003093469722589290526166355286597236559590668899913904403141495436611118050324070531 (-1046170821516482433797871/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_4 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3699351504741044392385280060172799680061453320216828792539316270481438683658457665138727175826261686653404632434230957285318493577612412298169025802781959122702807826571384758885914092845809447380892956710539315832501563637276657422958291216740483 (-1042828784697692228852241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_5 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711169362164480474120213564221965857212785595166659207100795138734722569959888303257836208584601957668360242494908216516413591680876981951671238299015516560118016145157303895357876516316851666976298883793586004868588833493970597989329915699839107 (-1046160185993399177060799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_6 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711027432435399957881351247345999637066360121279323945428689619774637983518560168368241652385077415093865401616101081922358773920924279405033138153881557721496936942831926007725470911221176450656080549202051869251334618521171059078056032701579393 (-209224032059475045794403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_7 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3711162772290841635597827080924727427436221785841177385316241143522265317026578711676138989461623552016058333621241543364343668760931108061900771810856392596754737099942132283801716596948598000625749312032372075499490610179388695290517969266626689 (-10461583184925524052543/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_8 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709548852328771607957079005358902269155628368654867724689099096195822538537732471276434522299587496922021623771647112302625037047329168453334922585467675561562501935870957449311615656927927354784642534499468090646223863053863245566725731158024454 (-1045703368383390432247443/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_9 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709627566155396584931001897857195051413236889483610865918988252936447636100480634670748035411180706011670946507217555728094746651467769163921730411849470052545244078097840860001955858423499107979859701140298837442699748875986969471090119115235590 (-2042432749496939830281/478027343750000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_10 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709729227328567152138497539302758661251467068322384685490465599092867178223870584638390127419530897655411899250591794577481075063362221610812318603158287038646554749517143532534650827551521032475222911715012343663385692009916054714921082070196486 (-4084977350958974688687/956054687500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_11 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709958622653216733098552051644398033696579151399945337975890458885021715059534375972010912217917716939632512425511104878817724503529089785122526670876254338317387060835738527213688467593066125390787945653954943591030461374755002979037229280878854 (-522909435059067613106643/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_12 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709202714657683143373258668044147591881988265622840291266174424532726054861290942886275677728297620835839541190838200115007952065334784867878338851541675517755890180339587304625490951764551329776704397817452574763584968752978521057479228811034754 (-261401449204248824841807/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_13 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3709688489927890807660928074891241796439929057647494456076284061888775816466741305225170923985624558994949406600369305233119042494047298987635240187085148994818725988560939034287615946015365537334831990838020644795991048959585593781730149087273222 (-65358919874355230849541/15296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0841_14 : ReplayLeaf 121 7 := (decodeReplayLeaf 16 3708928388376405529009047684186460393100159907791362105379785400064060410853570661647650030231568086279052726383339230808774471594485985365558765533762371470103640355016715880545304064274823343550178589277188666556558806113883339110340905617547523 (-261382109818974524482539/61187500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0841 : ChartTree 121 7 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0841_0)
            (.leaf leaf_relativeHlawka330Band0Box0841_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0841_2)
            (.leaf leaf_relativeHlawka330Band0Box0841_3)))
        (.leaf leaf_relativeHlawka330Band0Box0841_4))
      (.leaf leaf_relativeHlawka330Band0Box0841_5))
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0841_6)
            (.leaf leaf_relativeHlawka330Band0Box0841_7))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0841_8)
              (.leaf leaf_relativeHlawka330Band0Box0841_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0841_10)
              (.leaf leaf_relativeHlawka330Band0Box0841_11))))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0841_12)
          (.leaf leaf_relativeHlawka330Band0Box0841_13)))
      (.leaf leaf_relativeHlawka330Band0Box0841_14))

private def supportIndex_relativeHlawka330Band0Box0841 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0841_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0841.support (supportIndex_relativeHlawka330Band0Box0841 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0841_through121 : ∀ j : Fin 57, ((model_relativeHlawka330Band0Box0841.support (supportIndex_relativeHlawka330Band0Box0841 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0841 : ∀ j, ((model_relativeHlawka330Band0Box0841.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0841 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0841_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0841 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0841_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0841_0_valid : leaf_relativeHlawka330Band0Box0841_0.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0841_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_1_valid : leaf_relativeHlawka330Band0Box0841_1.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0841_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_2_valid : leaf_relativeHlawka330Band0Box0841_2.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0841_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_3_valid : leaf_relativeHlawka330Band0Box0841_3.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0841_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_4_valid : leaf_relativeHlawka330Band0Box0841_4.Valid model_relativeHlawka330Band0Box0841 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0841_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_5_valid : leaf_relativeHlawka330Band0Box0841_5.Valid model_relativeHlawka330Band0Box0841 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0841_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_6_valid : leaf_relativeHlawka330Band0Box0841_6.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0841_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_7_valid : leaf_relativeHlawka330Band0Box0841_7.Valid model_relativeHlawka330Band0Box0841 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0841_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_8_valid : leaf_relativeHlawka330Band0Box0841_8.Valid model_relativeHlawka330Band0Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0841_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_9_valid : leaf_relativeHlawka330Band0Box0841_9.Valid model_relativeHlawka330Band0Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0841_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_10_valid : leaf_relativeHlawka330Band0Box0841_10.Valid model_relativeHlawka330Band0Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0841_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_11_valid : leaf_relativeHlawka330Band0Box0841_11.Valid model_relativeHlawka330Band0Box0841 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0841_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_12_valid : leaf_relativeHlawka330Band0Box0841_12.Valid model_relativeHlawka330Band0Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0841_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_13_valid : leaf_relativeHlawka330Band0Box0841_13.Valid model_relativeHlawka330Band0Box0841 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0841_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0841_14_valid : leaf_relativeHlawka330Band0Box0841_14.Valid model_relativeHlawka330Band0Box0841 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0841) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0841_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0841 : tree_relativeHlawka330Band0Box0841.Valid model_relativeHlawka330Band0Box0841 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0841_0_valid,leaf_relativeHlawka330Band0Box0841_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0841_2_valid,leaf_relativeHlawka330Band0Box0841_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0841_4_valid⟩,leaf_relativeHlawka330Band0Box0841_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0841_6_valid,leaf_relativeHlawka330Band0Box0841_7_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0841_8_valid,leaf_relativeHlawka330Band0Box0841_9_valid⟩,⟨leaf_relativeHlawka330Band0Box0841_10_valid,leaf_relativeHlawka330Band0Box0841_11_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0841_12_valid,leaf_relativeHlawka330Band0Box0841_13_valid⟩⟩,leaf_relativeHlawka330Band0Box0841_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0841 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0841.orders model_relativeHlawka330Band0Box0841.signs := by
    simpa only [model_relativeHlawka330Band0Box0841,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0841.orders model_relativeHlawka330Band0Box0841.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0841.orders model_relativeHlawka330Band0Box0841.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0841.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0840_4_valid
    · exact cap_relativeHlawka330Band0Box0840_1_valid
    · exact cap_relativeHlawka330Band0Box0840_2_valid
    · exact cap_relativeHlawka330Band0Box0840_6_valid
    · exact cap_relativeHlawka330Band0Box0840_5_valid
    · exact cap_relativeHlawka330Band0Box0840_12_valid
    · exact cap_relativeHlawka330Band0Box0840_11_valid
  have hExtra : model_relativeHlawka330Band0Box0841.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0841.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0841,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0841.signs i (model_relativeHlawka330Band0Box0841.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0841 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0841,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0841 valid_relativeHlawka330Band0Box0841
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(107/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0840 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0841 p ha hb X h he ht

#print axioms solution
