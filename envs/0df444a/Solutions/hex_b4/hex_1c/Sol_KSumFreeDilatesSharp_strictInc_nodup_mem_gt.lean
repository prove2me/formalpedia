-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_nodup_mem_gt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:20:38.851666+00:00
-- url     : https://prove2.me/submissions/b97b82b3-1f2f-46e9-8f65-f3c1473934cd

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → ∀ z, z ∈ xs → p < z
  | _, [], _, _, h => by cases h
  | p, x :: xs, ⟨hpx, htail⟩, z, hz => by
    cases hz with
    | head => exact hpx
    | tail _ hmem =>
      exact Nat.lt_trans hpx (solution x xs htail z hmem)
