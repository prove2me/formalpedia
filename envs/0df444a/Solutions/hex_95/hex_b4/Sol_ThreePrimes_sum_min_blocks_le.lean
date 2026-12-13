-- Prove2me | solution 1 for ThreePrimes.sum_min_blocks_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.306412+00:00
-- url     : https://prove2.me/submissions/bdb33da6-5e8f-424b-acb1-e61d50e15faf

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_53.hex_9b.Thm_ThreePrimes_sum_min_block_le

open Finset ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (A : ℤ) (n : ℕ) :
    ∑ h ∈ Ioc A (A + n * (q / 2 : ℕ)), g h ≤
      n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Ioc A (A + ((n + 1 : ℕ) : ℤ) * (q / 2 : ℕ)) =
        Ioc A (A + n * (q / 2 : ℕ)) ∪
          Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ)) := by
      rw [Finset.Ioc_union_Ioc_eq_Ioc]
      · congr 1; push_cast; ring
      · have : (0 : ℤ) ≤ n * (q / 2 : ℕ) := by positivity
        linarith
      · have : (0 : ℤ) ≤ (q / 2 : ℕ) := by positivity
        linarith
    have hdisj : Disjoint (Ioc A (A + n * (q / 2 : ℕ)))
        (Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_Ioc] at hx hx'
      linarith
    rw [hsplit, sum_union hdisj]
    have hb := sum_min_block_le hq hcop hα hY g hgY hgd (A + n * (q / 2 : ℕ))
      (Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ))) subset_rfl
    calc _ ≤ n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) +
          (2 * Y + 4 * q * (1 + Real.log (2 * q))) := add_le_add ih hb
      _ = _ := by push_cast; ring
