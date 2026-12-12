-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.sumRange_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:53:54.489713+00:00
-- url     : https://prove2.me/submissions/c2b36d13-5091-42f0-8a9a-0a3b0cb4d00a

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have hNat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [ih, hNat, Int.add_mul, Int.one_mul]
