-- Prove2me | solution 1 for KoszulWordleCore.eulerian_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:09:41.03205+00:00
-- url     : https://prove2.me/submissions/e021b8e8-09f7-480c-aaa0-4fa2b09f861e

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution (n k : Nat) (h : n ≤ k) (hn : 1 ≤ n) : eulerian n k = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      unfold eulerian
      have hnot : ¬ (j + 1 ≤ m) := by omega
      simp [hnot]
