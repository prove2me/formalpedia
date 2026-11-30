-- Prove2me | solution 1 for Erdos274.Step4Criterion.pair_cube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:30.155007+00:00
-- url     : https://prove2.me/submissions/4bae263e-cf60-4ab3-8efb-a1d2952b9162

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution (M : ℕ) :
    ((6 * ((M : ℚ) + 1) - 1) / (6 * ((M : ℚ) + 1) - 2) *
        ((6 * ((M : ℚ) + 1) + 1) / (6 * ((M : ℚ) + 1)))) ^ 3 * (12 * ((M : ℚ) + 1) - 7) ≤
      12 * ((M : ℚ) + 1) + 5 := by
  have hM : (0 : ℚ) ≤ M := Nat.cast_nonneg M
  have h1 : 0 < 6 * ((M : ℚ) + 1) - 2 := by linarith
  have h2 : 0 < 6 * ((M : ℚ) + 1) := by linarith
  rw [div_mul_div_comm, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (mul_pos h1 h2) 3)]
  have key : 0 ≤ (12 * ((M : ℚ) + 1) + 5) * ((6 * ((M : ℚ) + 1) - 2) * (6 * ((M : ℚ) + 1))) ^ 3 -
      ((6 * ((M : ℚ) + 1) - 1) * (6 * ((M : ℚ) + 1) + 1)) ^ 3 * (12 * ((M : ℚ) + 1) - 7) := by
    ring_nf
    positivity
  linarith
end Erdos274.Step4Criterion
