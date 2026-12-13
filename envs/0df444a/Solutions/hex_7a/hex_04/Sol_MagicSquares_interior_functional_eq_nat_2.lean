-- Prove2me | solution 2 for MagicSquares.interior_functional_eq_nat
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:26:13.951742+00:00
-- url     : https://prove2.me/submissions/3498c6a9-c456-42ac-b4c5-6943cd5e739a

import Mathlib
import Definitions.hex_be.hex_2f.Def_MagicSquares
import Theorems.hex_32.hex_ea.Thm_MagicSquares_semi_magic_reciprocity
open MagicSquares

namespace MagicSquares

/-- `(-1) ^ (m ^ 2) = (-1) ^ m` for natural `m`: `m ^ 2` and `m` have the same parity. -/
lemma neg_one_pow_sq (m : ℕ) : (-1 : ℚ) ^ (m ^ 2) = (-1 : ℚ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · simp [sq, pow_mul, hm.neg_one_pow]
  · simp [sq, pow_mul, hm.neg_one_pow]

end MagicSquares

theorem solution (n : Nat) (hn : 1 <= n) (p : Polynomial Rat)
    (hp : forall t : Nat, p.eval (t : Rat) = (semiMagicCount n t : Rat)) (u : Nat) :
    p.eval (-(((n + u : Nat)) : Rat)) =
      (-1 : Rat) ^ ((n - 1) ^ 2) * p.eval ((u : Rat)) := by
  have hrec := MagicSquares.semi_magic_reciprocity n hn p hp (u : ℤ)
  have harg : (((-(n : ℤ) - (u : ℤ) : ℤ)) : ℚ) = -(((n + u : ℕ)) : ℚ) := by
    push_cast
    ring
  have hu : (((u : ℤ)) : ℚ) = ((u : ℚ)) := by push_cast; ring
  have hsign : (-1 : ℚ) ^ ((n - 1) ^ 2) = (-1 : ℚ) ^ (n - 1) := MagicSquares.neg_one_pow_sq (n - 1)
  rw [harg, hu, ← hsign] at hrec
  exact hrec
