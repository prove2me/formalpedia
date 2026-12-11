-- Prove2me | solution 1 for DiamondRigidity.setCoord_ne
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:42:28.951277+00:00
-- url     : https://prove2.me/submissions/361b1484-55cb-4ab5-9035-32306861b3f3

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} (x : GridPt n) (i : Fin n) (r : Nat) {j : Fin n}
    (h : j.val ≠ i.val) : setCoord x i r j = x j := by
  simp [setCoord, h]
