-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_pred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:00:45.499703+00:00
-- url     : https://prove2.me/submissions/c73740a4-ab2a-45c8-9453-56298b0b2ef1

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_03.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (T : Finset ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / ((l : ℝ) - 1) ≤ 2 * (1 + Real.log Y) ^ 2 := by
  calc ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / ((l : ℝ) - 1)
      ≤ ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l : ℝ) ≤ Y), 2 * (Real.log l / l) := by
        apply Finset.sum_le_sum
        intro l hl
        simp only [Finset.mem_filter] at hl
        have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.2.1
        have hlog : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
        rw [div_le_iff₀ (by linarith)]
        rw [show 2 * (Real.log l / l) * ((l : ℝ) - 1) = Real.log l * (2 * ((l : ℝ) - 1) / l) by
          field_simp]
        have : 1 ≤ 2 * ((l : ℝ) - 1) / l := by
          rw [le_div_iff₀ (by linarith)]; linarith
        nlinarith
    _ = 2 * ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / l := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / l := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          simp only [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1, by omega, hl.2.2⟩
        · intro l _ _
          have : (0:ℝ) ≤ l := by positivity
          rcases Nat.eq_zero_or_pos l with h | h
          · subst h; simp
          · have : (1:ℝ) ≤ l := by exact_mod_cast h
            exact div_nonneg (Real.log_nonneg this) (by linarith)
    _ ≤ 2 * (1 + Real.log Y) ^ 2 := by
        have := sum_log_div_le T Y hY
        linarith
end Formalism.MainNotions.TwistedPlaces.Sums
