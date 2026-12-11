-- Prove2me | solution 1 for LrsStructureRecovery.iterFrob_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:11:43.861751+00:00
-- url     : https://prove2.me/submissions/e814f2b2-c972-4796-8e83-f081468f7f08

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open LrsStructureRecovery

theorem solution (f : Int → Int) (hone : f 1 = 1) (i : Nat) :
    iterFrob f i 1 = 1 := by
  induction i with
  | zero => rfl
  | succ n ih => simp only [iterFrob, ih, hone]
