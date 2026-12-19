-- Prove2me | solution 1 for MixedPB.value_based_payments_invariant_under_scaling_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:39:37.43569+00:00
-- url     : https://prove2.me/submissions/389e85fc-089d-4dd0-a79a-2966bdcb8845

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace VBScale

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma pv (I : Instance n P) (μ : P → ℝ) (t : ℝ) (p : P) :
    projectValue I (fun q => t * μ q) p = t * projectValue I μ p := by
  unfold projectValue; ring

lemma contour (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (P₀ : Finset P) (p : P) :
    upperContour I (fun q => t * μ q) P₀ p = upperContour I μ P₀ p := by
  unfold upperContour
  simp only [pv, mul_le_mul_iff_of_pos_left ht]

lemma elig (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (B : ℝ) (P₀ : Finset P)
    (p : P) :
    ThresholdEligible I (fun q => t * μ q) B P₀ p ↔ ThresholdEligible I μ B P₀ p := by
  unfold ThresholdEligible
  rw [contour I μ t ht]

end VBScale

open VBScale in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (B_MES : ℝ) (P₀ : Finset P) :
    (∀ v, IsThresholdValue I (fun q => t * μ q) B_MES P₀ (t * v) ↔
      IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v, valueBasedPayment I (fun q => t * μ q) P₀ (t * v) = valueBasedPayment I μ P₀ v) ∧
    (∀ (π : Fin n → ℝ) v, IsValueBasedPayment I (fun q => t * μ q) B_MES P₀ π (t * v) ↔
      IsValueBasedPayment I μ B_MES P₀ π v) := by
  have hthr : ∀ v, IsThresholdValue I (fun q => t * μ q) B_MES P₀ (t * v) ↔
      IsThresholdValue I μ B_MES P₀ v := by
    intro v
    unfold IsThresholdValue
    simp only [elig I μ t ht, pv, mul_le_mul_iff_of_pos_left ht,
      mul_right_inj' ht.ne', mul_eq_zero, ht.ne', false_or]
  have hpay : ∀ v, valueBasedPayment I (fun q => t * μ q) P₀ (t * v) =
      valueBasedPayment I μ P₀ v := by
    intro v
    funext i
    unfold valueBasedPayment
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pv, ← mul_max_of_nonneg _ _ ht.le, mul_div_mul_left _ _ ht.ne']
  refine ⟨hthr, hpay, fun π v => ?_⟩
  unfold IsValueBasedPayment PositiveSatisfaction
  rw [hthr, hpay]
  simp only [mul_pos_iff_of_pos_left ht]
