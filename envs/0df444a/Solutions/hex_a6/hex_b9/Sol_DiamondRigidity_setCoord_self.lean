-- Prove2me | solution 1 for DiamondRigidity.setCoord_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:42:17.495433+00:00
-- url     : https://prove2.me/submissions/52283b8c-211f-4076-9c01-d06addd6fefa

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} (x : GridPt n) (i : Fin n) (r : Nat) :
    setCoord x i r i = r := by
  simp [setCoord]
