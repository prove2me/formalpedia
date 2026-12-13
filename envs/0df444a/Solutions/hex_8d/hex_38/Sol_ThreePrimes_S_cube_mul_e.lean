-- Prove2me | solution 1 for ThreePrimes.S_cube_mul_e
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.509886+00:00
-- url     : https://prove2.me/submissions/70710b50-b322-4ab0-9f48-d10078006e9f

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

end ThreePrimes
end

open Finset Complex ArithmeticFunction
open ThreePrimes
theorem solution (N M j : ℕ) :
    S N (j / M) ^ 3 * e (-(N * j / M)) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        ((Λ a * Λ b * Λ c : ℝ) : ℂ) * e (((a : ℝ) + b + c - N) * j / M) := by
  simp only [S, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  have : (((a : ℝ) + b + c - N) * j / M) =
      a * (j / M) + b * (j / M) + c * (j / M) + -(N * j / M) := by
    ring
  rw [this, e_add, e_add, e_add]
  push_cast
  ring
