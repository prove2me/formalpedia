-- Prove2me | solution 1 for SquareMaximality.Boundary.card_boundary_add_interiorComponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:22.86747+00:00
-- url     : https://prove2.me/submissions/a6e911bb-b193-49eb-975f-ccca798243a5

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
import Theorems.hex_91.hex_1c.Thm_SquareMaximality_Boundary_card_interiorComponents
import Theorems.hex_0c.hex_6c.Thm_SquareMaximality_Boundary_card_boundaryVacancies_add_card_interiorVacancies


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    (boundaryVacancies R S V).card +
        ∑ c : InteriorComponentIndex R S V,
          (interiorComponent R S V c).card = V.card := by
  rw [card_interiorComponents, card_boundaryVacancies_add_card_interiorVacancies]
end SquareMaximality.Boundary
