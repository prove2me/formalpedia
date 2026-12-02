-- Prove2me | solution 1 for SquareMaximality.Boundary.card_interiorComponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:27:29.984859+00:00
-- url     : https://prove2.me/submissions/af570282-249c-4cc5-aa9a-2622574cd931

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
import Theorems.hex_36.hex_4a.Thm_SquareMaximality_Boundary_interiorComponents_pairwiseDisjoint
import Theorems.hex_36.hex_9c.Thm_SquareMaximality_Boundary_allInteriorComponents_eq

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    ∑ c : InteriorComponentIndex R S V, (interiorComponent R S V c).card =
      (interiorVacancies R S V).card := by
  classical
  rw [← allInteriorComponents_eq R S V, allInteriorComponents,
    Finset.card_biUnion]
  intro c _ d _ hcd
  exact interiorComponents_pairwiseDisjoint R S V hcd
end SquareMaximality.Boundary
