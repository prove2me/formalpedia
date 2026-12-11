-- Prove2me | solution 1 for DiamondRigidity.Poset.lt_irrefl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:40:58.811598+00:00
-- url     : https://prove2.me/submissions/3a7097a0-50a7-44e8-b80b-f344a8b37647

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {x : α} : ¬ P.lt x x :=
  fun h => h.2 rfl
