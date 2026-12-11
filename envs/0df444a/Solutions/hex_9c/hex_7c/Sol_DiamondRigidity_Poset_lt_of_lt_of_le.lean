-- Prove2me | solution 1 for DiamondRigidity.Poset.lt_of_lt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:40:42.110459+00:00
-- url     : https://prove2.me/submissions/d02099bc-df0f-43cf-b1f7-7bdf9264c8df

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {x y z : α}
    (h1 : P.lt x y) (h2 : P.le y z) : P.lt x z := by
  refine ⟨P.le_trans x y z h1.1 h2, ?_⟩
  intro heq; subst heq
  exact h1.2 (P.le_antisymm x y h1.1 h2)
