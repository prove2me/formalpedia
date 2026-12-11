-- Prove2me | solution 2 for LrsStructureRecovery.iterFrob_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:13:17.987606+00:00
-- url     : https://prove2.me/submissions/c6aa6f65-28e6-4cc4-99d9-d52b0989d39e

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (f : Int → Int) (hone : f 1 = 1) (i : Nat) :
    iterFrob f i 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [iterFrob, ih, hone]
