-- Prove2me | solution 1 for DiamondRigidity.Poset.lt_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:40:07.72278+00:00
-- url     : https://prove2.me/submissions/7e697c10-37f2-4bde-aca7-4276b94fd868

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {x y z : α}
    (h1 : P.lt x y) (h2 : P.lt y z) : P.lt x z := by
  refine ⟨P.le_trans x y z h1.1 h2.1, ?_⟩
  intro heq; subst heq
  exact h1.2 (P.le_antisymm x y h1.1 h2.1)
