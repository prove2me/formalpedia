-- Prove2me | solution 1 for MagicSquares.interior_reciprocity_pos
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:28:02.565143+00:00
-- url     : https://prove2.me/submissions/4834af9f-a262-447e-ae13-2d5d92e7c416

import Theorems.hex_32.hex_ea.Thm_MagicSquares_semi_magic_reciprocity
import Theorems.hex_2b.hex_98.Thm_MagicSquares_semi_magic_vanishing
import Theorems.hex_c1.hex_93.Thm_MagicSquares_positive_shift_count
import Theorems.hex_fb.hex_e7.Thm_MagicSquares_positive_interior_small_zero
import Definitions.hex_f5.hex_9f.Def_MagicSquares_positiveInteriorCount

set_option autoImplicit false

open MagicSquares

/-! ## Auxiliary lemmas -/

/-- `m` and `m ^ 2` have the same parity, so `(-1) ^ m = (-1) ^ (m ^ 2)`. -/
lemma neg_one_pow_sq_eq (m : ℕ) : (-1 : ℚ) ^ m = (-1 : ℚ) ^ (m ^ 2) := by
  rcases Nat.even_or_odd m with hm | hm
  · have h2 : Even (m ^ 2) := hm.pow_of_ne_zero (n := 2) (by norm_num)
    rw [Even.neg_one_pow hm, Even.neg_one_pow h2]
  · have h2 : Odd (m ^ 2) := hm.pow
    rw [Odd.neg_one_pow hm, Odd.neg_one_pow h2]

/-- Cast normalisation: `-(n : ℤ) - (u : ℤ)` cast to `ℚ` is `-((n + u : ℕ) : ℚ)`. -/
lemma int_cast_neg_sub_nat (n u : ℕ) :
    (((-(n : ℤ) - (u : ℤ) : ℤ)) : ℚ) = -((n + u : ℕ) : ℚ) := by
  push_cast
  ring

/-! ## Target -/

theorem solution (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : ∀ t : ℕ, p.eval (t : ℚ) = (semiMagicCount n t : ℚ)) :
    ∀ t : ℕ, 1 ≤ t → p.eval (-(t : ℚ)) = (-1 : ℚ) ^ ((n - 1) ^ 2) *
      (positiveInteriorCount n t : ℚ) := by
  intro t ht
  rcases le_or_gt n t with hnt | hlt
  · -- Large case: `t = n + u`; reciprocity at `u`, then shift the count.
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hnt
    have hrec := semi_magic_reciprocity n hn p hp (u : ℤ)
    have hcast : ((-(n : ℤ) - (u : ℤ) : ℤ) : ℚ) = -((n + u : ℕ) : ℚ) :=
      int_cast_neg_sub_nat n u
    have hcast2 : (((u : ℤ)) : ℚ) = (u : ℚ) := by push_cast; ring
    rw [hcast, hcast2, hp u] at hrec
    have hshift : positiveInteriorCount n (n + u) = semiMagicCount n u := by
      rw [positive_shift_count n (n + u) hn (Nat.le_add_right n u)]
      simp
    -- fix the sign exponent: `(-1) ^ (n - 1) = (-1) ^ ((n - 1) ^ 2)`
    rw [neg_one_pow_sq_eq (n - 1)] at hrec
    rw [hshift]
    exact hrec
  · -- Small case: `1 ≤ t < n`; both sides vanish.
    have hvan :=
      semi_magic_vanishing n hn p hp (t : ℤ) (by omega) (by omega)
    have hcast : -(((t : ℤ)) : ℚ) = -(t : ℚ) := by push_cast; ring
    rw [hcast] at hvan
    have hzero : positiveInteriorCount n t = 0 := positive_interior_small_zero n t hn hlt
    rw [hzero, Nat.cast_zero, mul_zero]
    exact hvan
