-- Prove2me | solution 1 for Komlos.sum_step_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:30:34.858917+00:00
-- url     : https://prove2.me/submissions/2a579622-bff8-4ef7-b533-0bb6bd840379

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_ff.hex_72.Thm_Komlos_abs_step_le_one
public import Theorems.hex_68.hex_28.Thm_Komlos_step_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (s : Finset ℤ) : ∑ j ∈ s, step M j ^ 2 ≤ 2 * M := by
  rw [← sum_subset (s₁ := s ∩ Icc (1 - (M : ℤ)) M) inter_subset_left ?_]
  · refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro j _
      exact (sq_le_one_iff_abs_le_one _).2 (abs_step_le_one M j)
    · rw [nsmul_eq_mul, mul_one, ← Nat.cast_two, ← Nat.cast_mul, Nat.cast_le]
      apply (card_le_card inter_subset_right).trans_eq
      rw [Int.card_Icc]
      omega
  · intro j hj hj'
    rw [mem_inter, and_iff_right hj] at hj'
    rw [step_eq_zero hj', zero_pow two_ne_zero]
end Komlos
