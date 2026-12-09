-- Prove2me | solution 1 for KoszulWordleCore.eulerian_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:09:57.586664+00:00
-- url     : https://prove2.me/submissions/a0814077-0171-473e-842d-e9eaf0eca646

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution (n k : Nat) (h : k + 1 ≤ n) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by
  have heq : eulerian (n + 1) (k + 1) =
      if k + 1 ≤ n then (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k else 0 := rfl
  rw [heq]; simp [h]
