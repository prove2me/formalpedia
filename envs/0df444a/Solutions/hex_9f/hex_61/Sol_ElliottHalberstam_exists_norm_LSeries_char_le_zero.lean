-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_char_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.517046+00:00
-- url     : https://prove2.me/submissions/c7fd77f1-66a9-4345-83fb-80bd66cc2826

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_d0.hex_b0.Thm_ElliottHalberstam_exists_norm_LSeries_periodic_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

/-- The bound for a non-principal Dirichlet character. -/
theorem exists_norm_LSeries_char_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le j
  exact ⟨C, hC, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end Main

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ C * (1 + Real.log (q * ‖s‖)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_char_le 0
  refine ⟨max C 1, le_max_right _ _, fun q _ χ hχ s hs ↦ ?_⟩
  have h' := h q χ hχ s hs
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, pow_one] at h'
  have hsn : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
