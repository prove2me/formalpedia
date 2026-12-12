-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_nonprime_lt_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T08:41:30.192773+00:00
-- url     : https://prove2.me/submissions/6634655b-d294-4962-b5f0-f4c5d4489f12
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_dd.hex_90.Def_V2T64l_NonprimeMid
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_c9.hex_59.Thm_Helfgott_nonprime_small_kernel_book
import Theorems.hex_2e.hex_0b.Thm_Helfgott_nonprime_lt_large_book

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Prelim

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **`ψ(n) − θ(n) < 1.4262 √n` for `1 ≤ n < 10¹²`**. -/
theorem nonprime_small2 (n : ℕ) (h1 : 1 ≤ n) (h : n < 10 ^ 12) :
    ∑ m ∈ Icc 1 n, (if m.Prime then 0 else (Λ m : ℝ)) < 1.4262 * √n := by
  rcases le_or_gt n (10 ^ 6) with h6 | h6
  · exact Helfgott.nonprime_small_kernel_book n h1 h6
  · exact nonprime_mid h6.le h

variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (5.5)] for `y ≤ 10¹²`**. -/
theorem nonprime_lt_le_1e12 {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 10 ^ 12) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (Λ n : ℝ)) < 1.4262 * √y := by
  set n := ⌊y⌋₊ with hn
  have hny : (n : ℝ) ≤ y := Nat.floor_le hy.le
  have hsq : √(n : ℝ) ≤ √y := Real.sqrt_le_sqrt hny
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; positivity
  · rcases lt_or_ge n (10 ^ 12) with hn | hn
    · have := nonprime_small2 n hpos hn
      linarith
    · have hy12 : (10 ^ 12 : ℝ) ≤ y := le_trans (by exact_mod_cast hn) hny
      exact Helfgott.nonprime_lt_large_book y hy12

end TernaryGoldbach.Prelim

theorem solution (y : ℝ) (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) <
      1.4262 * Real.sqrt y := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  by_cases h : y ≤ 10 ^ 12
  · exact TernaryGoldbach.Prelim.nonprime_lt_le_1e12 hy h
  · push_neg at h
    exact Helfgott.nonprime_lt_large_book y h.le
