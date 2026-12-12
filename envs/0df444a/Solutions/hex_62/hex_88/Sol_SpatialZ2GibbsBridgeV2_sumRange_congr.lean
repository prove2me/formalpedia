-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:51:51.269126+00:00
-- url     : https://prove2.me/submissions/f7a58f16-adae-4d44-8758-92504198267d

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
