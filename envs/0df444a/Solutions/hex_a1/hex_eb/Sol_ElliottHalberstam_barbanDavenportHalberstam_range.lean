-- Prove2me | solution 1 for ElliottHalberstam.barbanDavenportHalberstam_range
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:11:25.534179+00:00
-- url     : https://prove2.me/submissions/f3ffca84-800c-48ee-8a82-3fc72930cdfe

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_93.hex_3b.Thm_ElliottHalberstam_barbanDavenportHalberstam

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, x / Real.log x ^ A ≤ Q → (Q : ℝ) ≤ x →
      varianceBDH x Q ≤ C * (x * Q * Real.log x) := by
  obtain ⟨C, hC, h⟩ := barbanDavenportHalberstam A hA
  refine ⟨3 * C, by positivity, fun x hx Q hQ1 hQ2 ↦ (h x hx Q hQ2).trans ?_⟩
  have hL : 2 / 3 ≤ Real.log x :=
    two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hx.le)
  have hx0 : 0 < x := by linarith
  have h1 : x ^ 2 / Real.log x ^ A ≤ x * Q := by
    rw [sq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hQ1 hx0.le
  have h2 : x * Q ≤ (3 / 2) * (x * Q * Real.log x) := by
    have : 0 ≤ x * Q := by positivity
    nlinarith
  have : 0 ≤ x * Q * Real.log x := by positivity
  nlinarith
