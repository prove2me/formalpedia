-- Prove2me | solution 1 for OppermannConjecture.upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T03:51:22.758817+00:00
-- url     : https://prove2.me/submissions/62ce9b10-9f87-455d-a106-b7f5c23bb52f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ed.hex_2a.Thm_LefebvreVariations_oppermann_of_le_300
import Theorems.hex_d3.hex_9b.Thm_OppermannConjecture_upper_of_gt_300

open Set

-- Upper half of Oppermann's conjecture: the range `2 ≤ n ≤ 300` is already
-- certified by `LefebvreVariations.oppermann_of_le_300`; the remaining tail
-- `n > 300` is the single open obligation.
theorem solution (n : ℕ) (h : n > 1) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∈ Ioo (n ^ 2) (n ^ 2 + n) := by
  by_cases hn : n ≤ 300
  · exact (LefebvreVariations.oppermann_of_le_300 n h hn).2
  · exact OppermannConjecture.upper_of_gt_300 n (Nat.lt_of_not_le hn)
