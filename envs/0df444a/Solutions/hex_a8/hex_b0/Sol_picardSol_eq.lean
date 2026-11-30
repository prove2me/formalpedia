-- Prove2me | solution 1 for picardSol_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:44.529048+00:00
-- url     : https://prove2.me/submissions/7657a7f2-9739-49eb-bc9b-309514adf94e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_fa.hex_66.Thm_picardTerm_zero
public import Theorems.hex_e5.hex_0f.Thm_picardTerm_succ
public import Theorems.hex_41.hex_a1.Thm_continuous_picardTerm
public import Theorems.hex_87.hex_c9.Thm_norm_picardTerm_le_of_abs_le
public import Theorems.hex_49.hex_33.Thm_summable_picardTerm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} (hC : Continuous C) {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M) (t : ℝ) :
    picardSol C t = 1 + ∫ s in (0 : ℝ)..t, C s * picardSol C s := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold picardSol
  rw [(summable_picardTerm hM t).tsum_eq_zero_add, picardTerm_zero]
  congr 1
  simp only [picardTerm_succ]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := t) (F := fun n s => C s * picardTerm C n s)
    (f := fun s => C s * ∑' n, picardTerm C n s)
    (fun n s => M * (‖(1 : 𝔸)‖ * ((M * |t|) ^ n / n.factorial)))
    (fun n => (hC.mul (continuous_picardTerm hC n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun s hs => by
      have hst : |s| ≤ |t| := by
        rcases hs with ⟨h1, h2⟩
        rcases le_total 0 t with h | h
        · simp only [min_eq_left h, max_eq_right h] at h1 h2
          rw [abs_of_pos h1, abs_of_nonneg h]; exact h2
        · simp only [min_eq_right h, max_eq_left h] at h1 h2
          rw [abs_of_nonpos h2, abs_of_nonpos h]; linarith
      calc ‖C s * picardTerm C n s‖ ≤ ‖C s‖ * ‖picardTerm C n s‖ := norm_mul_le _ _
        _ ≤ _ := mul_le_mul (hM s) (norm_picardTerm_le_of_abs_le hM n hst)
            (norm_nonneg _) hM0)
    (Eventually.of_forall fun s _ =>
      ((Real.summable_pow_div_factorial (M * |t|)).mul_left _).mul_left _)
    _root_.intervalIntegrable_const
    (Eventually.of_forall fun s _ =>
      ((summable_picardTerm hM s).hasSum.mul_left (C s)))
  exact hsum.tsum_eq
