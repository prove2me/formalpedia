-- Prove2me | solution 1 for DiamondRigidity.gridLe_setCoord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:42:45.870468+00:00
-- url     : https://prove2.me/submissions/04cdd116-d632-4fca-869e-dec246a01e86

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} (x : GridPt n) (i : Fin n) {r : Nat}
    (hr : x i ≤ r) : gridLe x (setCoord x i r) := by
  intro j
  simp only [setCoord]
  split
  · next h =>
    have hj : j = i := Fin.ext h
    subst hj; exact hr
  · exact Nat.le_refl _
