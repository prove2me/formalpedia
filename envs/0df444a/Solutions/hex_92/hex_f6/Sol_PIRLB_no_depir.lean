-- Prove2me | solution 1 for PIRLB.no_depir
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:07.66966+00:00
-- url     : https://prove2.me/submissions/9c40ece8-1baf-43be-8d28-41c23f7400e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_9e.Thm_PIRLB_compress
import Theorems.hex_89.hex_58.Thm_PIRLB_index_bound
open Filter Topology

open PIRLB

theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ (t q : ℕ) (ε δ : ℝ) (P : Scheme n 1 0),
    100 * t < n → 9 / 10 ≤ ε → δ ≤ 1 / 20 →
    P.OracleFree → P.ViewBits t → P.SrvQueries q → P.Correct ε → ¬ P.Private δ q := by
  refine ⟨5, ?_⟩
  intro n hn t q ε δ P ht hε hδ hfree hview hq hcor hpriv
  obtain ⟨T, hT⟩ := compress (by omega) P t q ε δ hfree hview hq hcor hpriv
  have hub : T.success < 0.6 := index_bound n t ht T
  have hloss : (2 : ℝ) ^ (2 - (n : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [if_pos (rfl : (0 : ℕ) = 0)] at hT
  norm_num at hloss hub
  linarith
