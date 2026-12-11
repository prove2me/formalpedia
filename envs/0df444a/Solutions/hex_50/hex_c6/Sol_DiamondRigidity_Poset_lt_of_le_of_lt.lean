-- Prove2me | solution 1 for DiamondRigidity.Poset.lt_of_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:40:25.112041+00:00
-- url     : https://prove2.me/submissions/a22c7008-f537-48d2-9e17-8f51b955da9e

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {x y z : α}
    (h1 : P.le x y) (h2 : P.lt y z) : P.lt x z := by
  refine ⟨P.le_trans x y z h1 h2.1, ?_⟩
  intro heq; subst heq
  exact h2.2 (P.le_antisymm y x h2.1 h1)
