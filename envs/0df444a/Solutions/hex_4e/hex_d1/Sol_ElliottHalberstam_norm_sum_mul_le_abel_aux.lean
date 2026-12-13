-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_mul_le_abel_aux
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:14:21.673955+00:00
-- url     : https://prove2.me/submissions/6cdb52e8-50ec-4a72-87f0-a62c8c8599c2

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

section
open Finset

namespace ElliottHalberstam

/-- Summation by parts. -/
theorem sum_mul_eq_abel (c g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, c n * g n = (∑ n ∈ Ico a b, c n) * g b
      - ∑ n ∈ Ico a b, (∑ m ∈ Ico a (n + 1), c m) * (g (n + 1) - g n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    simp only [sum_Ico_succ_top hab, ih]
    ring

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (c g : ℕ → ℂ) (B : ℝ) (a b : ℕ) (hab : a ≤ b)
    (hB : ∀ m, a ≤ m → m ≤ b → ‖∑ n ∈ Ico a m, c n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, c n * g n‖ ≤ B * (‖g b‖ + ∑ n ∈ Ico a b, ‖g (n + 1) - g n‖) := by
  rw [sum_mul_eq_abel c g a b hab, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans
    (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)))
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB b hab le_rfl) (norm_nonneg _)
  · have hn' := mem_Ico.1 hn
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (n + 1) (by omega) (by omega)) (norm_nonneg _)
