-- Prove2me | solution 1 for syracuse_minimal_period_ge_fortytwoninetysix_eq_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Zexuan Liu
-- created : 2026-09-10T01:33:52.354991+00:00
-- url     : https://prove2.me/submissions/cc81c748-5cb5-4cd0-8286-344f4edda63d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Theorems.hex_1f.hex_75.Thm_syracuse_period_le_fortyninesixty_eq_one
import Theorems.hex_39.hex_d4.Thm_syracuse_minimal_period_ge_fortyninesixtyone_eq_one

/-- Least period at least 4296 splits at 4961: periods 4296..4960 are excluded outright by the
margin criterion at threshold 1883432, and periods ≥ 4961 are the remaining frontier. -/
theorem solution (m p : ℕ) (hm : 0 < m) (hp : 4296 ≤ p) (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ k : ℕ, 0 < k → k < p → syracuseStep^[k] m ≠ m) : m = 1 := by
  rcases Nat.lt_or_ge p 4961 with h | h
  · exact syracuse_period_le_fortyninesixty_eq_one m p hm (by omega) (by omega) hcyc
  · exact syracuse_minimal_period_ge_fortyninesixtyone_eq_one m p hm h hcyc hmin
