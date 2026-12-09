-- Prove2me | solution 1 for PolyMasterEqCore.ipow_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:03:19.617584+00:00
-- url     : https://prove2.me/submissions/027be7ff-3115-4f9a-9af3-36eb9b85c784

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem solution (r : Int) (a b : Nat) : ipow r (a + b) = ipow r a * ipow r b := by
  induction a with
  | zero => simp [ipow]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    change r * ipow r (a + b) = (r * ipow r a) * ipow r b
    rw [ih, Int.mul_assoc]
