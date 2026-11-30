-- Prove2me | solution 1 for Hlawka330.b3r90
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:19:25.717892+00:00
-- url     : https://prove2.me/submissions/8512c6eb-f5b4-429d-b633-65de894c16dc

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

def gridExponentsRelative2237d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219550527665, 10219550527668), (10440458897892, 10440458897895), (10662712743656, 10662712743659),
  (10886299994042, 10886299994045), (11111208862899, 11111208862902), (11337427838075, 11337427838078), (11564945671210, 11564945671213),
  (11793751368056, 11793751368059), (12023834179273, 12023834179276), (12255183591683, 12255183591686), (12487789319951, 12487789319954),
  (12721641298671, 12721641298674), (12956729674817, 12956729674820), (13193044800558, 13193044800561), (13430577226403, 13430577226406),
  (13669317694652, 13669317694655), (13909257133155, 13909257133158), (14150386649340, 14150386649343), (14392697524502, 14392697524505),
  (14636181208352, 14636181208355), (14880829313787, 14880829313790), (15126633611888, 15126633611891), (15373586027129, 15373586027132),
  (15621678632785, 15621678632788), (15870903646522, 15870903646525), (16121253426172, 16121253426175), (16372720465677, 16372720465680),
  (16625297391191, 16625297391194), (16878976957336, 16878976957339), (17133752043604, 17133752043607), (17389615650896, 17389615650899),
  (17646560898194, 17646560898197), (17904581019354, 17904581019357), (18163669360026, 18163669360029), (18423819374677, 18423819374680),
  (18685024623734, 18685024623737), (18947278770819, 18947278770822), (19210575580090, 19210575580093), (19474908913673, 19474908913676),
  (19740272729186, 19740272729189), (20006661077349, 20006661077352), (20274068099668, 20274068099671), (20542488026214, 20542488026217),
  (20811915173459, 20811915173462), (21082343942198, 21082343942201), (21353768815532, 21353768815535), (21626184356920, 21626184356923),
  (21899585208294, 21899585208297), (22173966088234, 22173966088237), (22449321790201, 22449321790204), (22725647180828, 22725647180831),
  (23002937198265, 23002937198268), (23281186850568, 23281186850571), (23560391214148, 23560391214151), (23840545432261, 23840545432264),
  (24121644713546, 24121644713549), (24403684330605, 24403684330608), (24686659618629, 24686659618632), (24970565974059, 24970565974062),
  (25255398853293, 25255398853296), (25541153771425, 25541153771428), (25827826301022, 25827826301025), (26115412070939, 26115412070942),
  (26403906765161, 26403906765164)
]

def supportGridRelative2237d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2237d640n64[i.val]!⟩

theorem supportGridValidRelative2237d640n64 : supportGridRelative2237d640n64.Valid (2237/1597:ℚ) (2237/1597:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (559/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219445601851/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (750306466621/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219445601851/1000000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219445601851/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(559/160:ℚ)) ⟨1219445601851, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1711883618969/1250000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1711883618969/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(559/160:ℚ)) ⟨1711883618969, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (559/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(113929547/89700000:ℚ),(6741657249/3214250000:ℚ),(727283/1000000:ℚ),(219445601851/1000000000000:ℚ),(750306466621/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0900_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_0_valid : cap_relativeHlawka330Band3Box0900_0.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_0) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(711/2500000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_1_valid : cap_relativeHlawka330Band3Box0900_1.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_1) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998353654347/10000000000000:ℚ),(58371/20000000:ℚ),(8007/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_2_valid : cap_relativeHlawka330Band3Box0900_2.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_2) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(39056068971/39062500000:ℚ),(58371/20000000:ℚ),(14219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_3_valid : cap_relativeHlawka330Band3Box0900_3.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_3) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998353731413/5000000000000:ℚ),(145921/50000000:ℚ),(145921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_4_valid : cap_relativeHlawka330Band3Box0900_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_4) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(160067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_5_valid : cap_relativeHlawka330Band3Box0900_5.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_5) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(160067/100000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_6_valid : cap_relativeHlawka330Band3Box0900_6.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_6) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(7029/781250:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_7_valid : cap_relativeHlawka330Band3Box0900_7.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_7) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9963041129251/10000000000000:ℚ),(819231/50000000:ℚ),(819231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_8_valid : cap_relativeHlawka330Band3Box0900_8.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_8) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(179853/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_9_valid : cap_relativeHlawka330Band3Box0900_9.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_9) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7029/781250:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_10_valid : cap_relativeHlawka330Band3Box0900_10.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_10) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0900_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(179853/20000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0900_11_valid : cap_relativeHlawka330Band3Box0900_11.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0900_11) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0900 : ChartReplay 64 142 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2237d640n64 (by decide) (2237/1597:ℚ) 8691269481552601333415924746202383706120155112358772986502057130047789858971247949694207904437486961192307720476719357591141748771374392844796842819549085091375691629249707679377930165947705531820326626518435605122104299104144268570212883977882386961275475403583268564578163694214937991402092833602394051427088743743441390701765457464219560726740800915167763497556636002467538792520000921428592207587255167020909807659585567086392577128255642316049080251950369008155512331540839999014675561229551084343821428812790376019896220140259149273126213131694815524289624622479917152079922197056578926385033357537012457682229822997422501570050222985582417272160631098437740034478187217322412297240111605046138849257884023881027354488654133514395826514034242184990359237809448779660735781106988733535932105726980831281895872728594865442460869922123713195480736434792121619994985955511005369048463922191204831545490906618307697644028046508766643592241233359202991617802196476474210557239181509959544556077768916492644329502246738263405475786993687303586918842647721488656675307386990139345462327469214152894351471480311977865062056459495456513736591648968175279668308700524662608857335436466838337531848254286648996102935325979186984744807756646167313721887210145732363821715285038423587709902260687395823951067723753650481544910805646562265023409303129233345631041973600187092431690026977865340440503408503781945222064140614119658664955562518860934785909016188333418795320239890338244498437949533115336728905756177037517148787707368652929227442337597196032552475666007637488507851177668603445182283394985727518281647034631484762852310688691792399307724983829288791656609364519460848029491685301431182076410303626972818318663576190025093188299253304676871576650344324282731532038617309701934310127852441467627185221548164924702764826559148220445791344278981800282014674462441480369988945210490488897077534121448728786494536632558025739668164652926430477423667938905718802275599510786480415979830849680087552476616933231592504197672603878471700120724364182209080617548128929842612227020975297453495836906614156939662856444292183553998239913848020141019941089721318717786772297925634871961492738871617318557184683345343674764330189193723922663403002128159767970195337455441906483471188648054065339539399696480318999822743428898240611138176931581225581747626461564188254508699991199710916089762391034445819418937612419035132271372892937511085128151820288345063524730651601652949914642632567372309748563022846665605800955171576467116080318443421876504837030688488078528099465454574455002733685314748259905224812107508782905590939257425101608169982577456304621012153227328608518704550789009851338634255814111639771707882743444007664769274690528416862434789613594701022966733948409655414413740908491638476467323749960706275178278350267970107240813087395436487543642109547083876028193081626090584361485479456169873760130626196494841705839984109594802420486224046979621721554724199180613821410040399817729278610429388950000418532830515813472900354760613131176811851617752892560694836271793011502297900804739436289618764650302948075469199709672857796684818950669526802335291075272174057080907886158424433175281946024134668001348948366207444161787944570298800798996909669034509016123433563993027685845805346835234162928161673722865227885746002540603961665626532404030153431017010042529882769032867659462835976383052648074358471836812348902613083979938640087437957645302240173017428968495585251360971363924863552092511086105619542709020389347051866169455734816828197233043838568846163285048153115268257433004298104906264831424382146303839781930384744870475531554500781962583744451071659623565615417 j.val
  caps := ![cap_relativeHlawka330Band3Box0900_0,cap_relativeHlawka330Band3Box0900_1,cap_relativeHlawka330Band3Box0900_2,cap_relativeHlawka330Band3Box0900_3,cap_relativeHlawka330Band3Box0900_4,cap_relativeHlawka330Band3Box0900_5,cap_relativeHlawka330Band3Box0900_6,cap_relativeHlawka330Band3Box0900_7,cap_relativeHlawka330Band3Box0900_8,cap_relativeHlawka330Band3Box0900_9,cap_relativeHlawka330Band3Box0900_10,cap_relativeHlawka330Band3Box0900_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0900_0 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4009801988631251394551233009912543428642195068615275266589189632363214143920999944898583304610251465436148071707038412474857230912550762688094624279206870482408158562507110012709713526719850832163332205071023459771583575605692982117875682006196480 (-13808891607454251291/2990000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_1 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4009686548631381672445081413511845063822199989209222836548595745595918923897928308988887107017878834294671873977657212843781756688469133175985703762074348262188383566819900331442869445151030019044969986148456498071584754519993898522234310692102400 (-43151542848845783522163/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_2 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011170442312011505158114332612208897295256703665233354256672926263814051555376732343565546058512105922710051609499326206341359159874788940866742720592072352909688412217470538614091516755109130276559434935887774815746934411767457491341417656066177 (-345340096623039920841357/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_3 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011286533485165205729865618179371186464182956505868012320466694241828456410803311303652993393639901188804580112487633500886793099732929774205718184577000035051567972554611119277255856593176633693968611909721438895192312651794970818082330641748099 (-345350095034425565268661/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_4 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011466361499402054074494397464324561543063467868764650401447682932283898485086663754733975625064852920717310687673898681174237160557683884171146069366869916394962132700831533502188412873677689669380282106013146378529994165321177233050347490697476 (-43170697578046303814711/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_5 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011741990127248831294987253146160249716037615684299227530223011122762853017338023528873057457794633264393990110706931616721980462746005448021309692889439190662290554535457709148668323977623335720381697951624310622383606955999354168600338596815108 (-863473265786611743/186875000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_6 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011823647257119961724463765303421993449638285362094747476970982515921529634964079983557416601960660211346208206692481547719517199961889519568981967312983596909029153129952667537825226452833756179022426593319193215770264539008538540076884576362752 (-13815853475831126157/2990000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_7 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011803070181331235791342480643611395287518873154058116873397234262450829800217126405693763887293914715586189482869646096816009037521401991739508878982711076577261499244254989042723632818662610971823824969876172499466182299576090919255066833248512 (-69078914008919398370807/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_8 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011694584712139625991279989746136500941434652849267503696358715376082658218019181907045323265233564771634188501096548424624042237158600180838304798599572310512278942685092734905382641785548138550194926616728730228618072703777931964885060990722304 (-345385227311875008690597/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_9 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010802841969467821834772692144025304464542210415839949505460302618495941512550288652293726390655173211758769902065669762973346198460331937106043955229078306378870104478031133220526889553819350837461378817313124375077810026059672849260188630651010 (-345308450768055754806719/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_10 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010610980272934401978265811194156188017606170904295690946726787648810325283611640719979787432854286621158274540400753535129773169221262715603616285084252145524318337080801533354945055746806877704589253867868542484032325162314615415245949582721154 (-5395186486299382741713/1167968750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_11 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011011972781505637874950380613166072642337553635246187241110134799605863291563209582982259941527967747858619717983805756021881473420651088518705927265853476338047352399093715140240595273428320711175639369525183331889261258784601786893371965984896 (-345326458644352247976351/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_12 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4009698165562776894496891181082499468550441774001941193706020639129148751415412863358031702078869347900296420417997111687863755636516587270770540202629530497804276777932307969692587856254570316398643900676554352740674702262009724460997875292356738 (-69042670463657727984193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_13 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010803779658997495158240652436905261574217885144302978801741719739381922449045737642757213967754245928123287367237559917425700765621137734347725274211848620512052047415319946094092443216859610589265420311816758403184285936124779083976701078855808 (-6906170649409616037/1495000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_14 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4009501641465526718942014884595445207287968467471331822206702116722424346191057362810125334843108724067943896005643970962828093761534085280092531720732225792141850939717651204247277602018561903733500436548676162405842672259988494408604897028673666 (-86299105313009301181767/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_15 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011804059964723648569469981120887933209883692588121748206918478331363954405558234991213155579254343871576726517515548509118856139478671662391831561911778669494998922457307469419306889751746186805776462093300022257734514300240689964777666875355264 (-690789306368386113/149500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_16 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011769235217470887445870257694104707485654064173491309347958848162446848470422767089429929420891612859552147143678385487627752888765085621240731045831204220122627817594079972579726940402682057216706143912939238946904547245167379334022705124249728 (-43173956639293907236829/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_17 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4011752278665143090332180885010209478874655222338737346555063145269781943178088862871854726729807194803977330426379141066220512852298533201893530171303774353680222157186381531377016405152185350085931873572005787631111066873830841920196446101627146 (-86347548157193165630579/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_18 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010543518720664469164463221230102959602980269445389368598182703622432207866265542036317935147738642198062972031287324996793359145921796818221175541899343600005770396332893922083789995974350913296716366112105291992024963080745335474541277912686848 (-69057225987171183730807/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_19 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010528437547396026204444498369691327872810468517098917600474739979941516114410222701002726980435781922656038848790987022400136955308042776695069628711518431721952085183995469579438983351357661066573524524417471556372364693482837950316274947645701 (-43160603109725970406921/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_20 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4002047739019096383673957394201184147880097832505621560955681518387259248360291248930633577162702571105161211376093604507806196180914827896102889362469086388832679106479721781755685802583556539146690791537128120210085388293390252315079810379079943 (-5383666906823513666713/1167968750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0900_21 : ReplayLeaf 142 12 := (decodeReplayLeaf 16 4010096397096621717014757766085530222178124246359220670795754917998939203843929592626855505667365549568783395106314870162860836195777452265587740161753153857302635392038597931236543370011253015822873652681140436854116290313686483062510044387577986 (-86311907173726833969421/18687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0900 : ChartTree 142 12 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0900_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0900_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0900_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0900_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band3Box0900_4)
                        (.leaf leaf_relativeHlawka330Band3Box0900_5))))))
              (.leaf leaf_relativeHlawka330Band3Box0900_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0900_7)
              (.leaf leaf_relativeHlawka330Band3Box0900_8)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0900_9)
            (.leaf leaf_relativeHlawka330Band3Box0900_10)))
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0900_11)
              (.leaf leaf_relativeHlawka330Band3Box0900_12))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0900_13)
              (.leaf leaf_relativeHlawka330Band3Box0900_14)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0900_15)
            (.leaf leaf_relativeHlawka330Band3Box0900_16))))
      (.leaf leaf_relativeHlawka330Band3Box0900_17))
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0900_18)
          (.leaf leaf_relativeHlawka330Band3Box0900_19))
        (.leaf leaf_relativeHlawka330Band3Box0900_20))
      (.leaf leaf_relativeHlawka330Band3Box0900_21))

private def supportIndex_relativeHlawka330Band3Box0900 {n : ℕ} (start : ℕ) (h : start+n≤142)
    (j : Fin n) : Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0900_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0900.support (supportIndex_relativeHlawka330Band3Box0900 0 (by decide) j)).witness).Valid supportGridRelative2237d640n64 (2237/1597:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0900_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0900.support (supportIndex_relativeHlawka330Band3Box0900 64 (by decide) j)).witness).Valid supportGridRelative2237d640n64 (2237/1597:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0900_through142 : ∀ j : Fin 14, ((model_relativeHlawka330Band3Box0900.support (supportIndex_relativeHlawka330Band3Box0900 128 (by decide) j)).witness).Valid supportGridRelative2237d640n64 (2237/1597:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0900 : ∀ j, ((model_relativeHlawka330Band3Box0900.support j).witness).Valid supportGridRelative2237d640n64 (2237/1597:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0900 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0900_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0900 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0900_through128 a
    rwa [hEq] at hValid
  by_cases ht142 : j.val<142
  · let a : Fin 14 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0900 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0900_through142 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0900_0_valid : leaf_relativeHlawka330Band3Box0900_0.Valid model_relativeHlawka330Band3Box0900 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0900_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_1_valid : leaf_relativeHlawka330Band3Box0900_1.Valid model_relativeHlawka330Band3Box0900 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0900_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_2_valid : leaf_relativeHlawka330Band3Box0900_2.Valid model_relativeHlawka330Band3Box0900 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0900_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_3_valid : leaf_relativeHlawka330Band3Box0900_3.Valid model_relativeHlawka330Band3Box0900 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0900_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_4_valid : leaf_relativeHlawka330Band3Box0900_4.Valid model_relativeHlawka330Band3Box0900 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0900_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_5_valid : leaf_relativeHlawka330Band3Box0900_5.Valid model_relativeHlawka330Band3Box0900 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0900_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_6_valid : leaf_relativeHlawka330Band3Box0900_6.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0900_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_7_valid : leaf_relativeHlawka330Band3Box0900_7.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0900_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_8_valid : leaf_relativeHlawka330Band3Box0900_8.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0900_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_9_valid : leaf_relativeHlawka330Band3Box0900_9.Valid model_relativeHlawka330Band3Box0900 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0900_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_10_valid : leaf_relativeHlawka330Band3Box0900_10.Valid model_relativeHlawka330Band3Box0900 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0900_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_11_valid : leaf_relativeHlawka330Band3Box0900_11.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0900_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_12_valid : leaf_relativeHlawka330Band3Box0900_12.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0900_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_13_valid : leaf_relativeHlawka330Band3Box0900_13.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0900_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_14_valid : leaf_relativeHlawka330Band3Box0900_14.Valid model_relativeHlawka330Band3Box0900 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0900_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_15_valid : leaf_relativeHlawka330Band3Box0900_15.Valid model_relativeHlawka330Band3Box0900 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0900_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_16_valid : leaf_relativeHlawka330Band3Box0900_16.Valid model_relativeHlawka330Band3Box0900 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0900_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_17_valid : leaf_relativeHlawka330Band3Box0900_17.Valid model_relativeHlawka330Band3Box0900 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0900_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_18_valid : leaf_relativeHlawka330Band3Box0900_18.Valid model_relativeHlawka330Band3Box0900 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0900_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_19_valid : leaf_relativeHlawka330Band3Box0900_19.Valid model_relativeHlawka330Band3Box0900 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0900_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_20_valid : leaf_relativeHlawka330Band3Box0900_20.Valid model_relativeHlawka330Band3Box0900 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0900_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0900_21_valid : leaf_relativeHlawka330Band3Box0900_21.Valid model_relativeHlawka330Band3Box0900 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0900) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0900_21 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0900 : tree_relativeHlawka330Band3Box0900.Valid model_relativeHlawka330Band3Box0900 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0900_0_valid,⟨leaf_relativeHlawka330Band3Box0900_1_valid,⟨leaf_relativeHlawka330Band3Box0900_2_valid,⟨leaf_relativeHlawka330Band3Box0900_3_valid,⟨leaf_relativeHlawka330Band3Box0900_4_valid,leaf_relativeHlawka330Band3Box0900_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0900_6_valid⟩,⟨leaf_relativeHlawka330Band3Box0900_7_valid,leaf_relativeHlawka330Band3Box0900_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0900_9_valid,leaf_relativeHlawka330Band3Box0900_10_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0900_11_valid,leaf_relativeHlawka330Band3Box0900_12_valid⟩,⟨leaf_relativeHlawka330Band3Box0900_13_valid,leaf_relativeHlawka330Band3Box0900_14_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0900_15_valid,leaf_relativeHlawka330Band3Box0900_16_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0900_17_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0900_18_valid,leaf_relativeHlawka330Band3Box0900_19_valid⟩,leaf_relativeHlawka330Band3Box0900_20_valid⟩,leaf_relativeHlawka330Band3Box0900_21_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0900 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(2237/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0900.orders model_relativeHlawka330Band3Box0900.signs := by
    simpa only [model_relativeHlawka330Band3Box0900,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0900.orders model_relativeHlawka330Band3Box0900.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0900.orders model_relativeHlawka330Band3Box0900.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0900.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0900_0_valid
    · exact cap_relativeHlawka330Band3Box0900_1_valid
    · exact cap_relativeHlawka330Band3Box0900_2_valid
    · exact cap_relativeHlawka330Band3Box0900_3_valid
    · exact cap_relativeHlawka330Band3Box0900_4_valid
    · exact cap_relativeHlawka330Band3Box0900_5_valid
    · exact cap_relativeHlawka330Band3Box0900_6_valid
    · exact cap_relativeHlawka330Band3Box0900_7_valid
    · exact cap_relativeHlawka330Band3Box0900_8_valid
    · exact cap_relativeHlawka330Band3Box0900_9_valid
    · exact cap_relativeHlawka330Band3Box0900_10_valid
    · exact cap_relativeHlawka330Band3Box0900_11_valid
  have hExtra : model_relativeHlawka330Band3Box0900.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0900.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0900,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0900.signs i (model_relativeHlawka330Band3Box0900.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0900 p (559/160 : ℝ) (2237/640:ℚ) (2237/1597:ℚ) supportGridRelative2237d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2237d640n64,support_relativeHlawka330Band3Box0900,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0900 valid_relativeHlawka330Band3Box0900
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (559/160 : ℝ)≤p) (hb : p≤(2237/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0900 p ha hb X h he ht

#print axioms solution
