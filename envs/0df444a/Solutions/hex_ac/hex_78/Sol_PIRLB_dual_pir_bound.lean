-- Prove2me | solution 1 for PIRLB.dual_pir_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:05.447645+00:00
-- url     : https://prove2.me/submissions/bccd5976-d167-44b4-a659-17dc50c4516f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_3e.hex_06.Thm_PIRLB_guess_hint
import Theorems.hex_33.hex_a1.Thm_PIRLB_subkey_bound
open Filter Topology

open PIRLB

theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ t k h : ℕ, 2 * t ≤ n →
    1000 * Real.logb 2 n ≤ k → (k : ℝ) ≤ 0.19 * n →
    ∀ T : DualPIR n k t h, T.success ≤ (2 : ℝ) ^ ((h : ℝ) - 0.15 * k) := by
  obtain ⟨N, hN⟩ := subkey_bound
  refine ⟨N, fun n hn t k h ht hk1 hk2 T => ?_⟩
  obtain ⟨A₁, A₂, hA⟩ := guess_hint T
  calc T.success ≤ (2 : ℝ) ^ h * subkeySuccess A₁ A₂ := hA
    _ ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ (-(0.15 * (k : ℝ))) := by
        gcongr; exact hN n hn t k ht hk1 hk2 A₁ A₂
    _ = (2 : ℝ) ^ ((h : ℝ) - 0.15 * k) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
