-- Prove2me | solution 1 for SquareMaximality.Dual.interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:02:15.612154+00:00
-- url     : https://prove2.me/submissions/6f017f56-2c6c-425b-8ab6-d45f483473eb

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Theorems.hex_28.hex_21.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfDeletionComplementLaws

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (A : Finset Point)
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    InteriorPlanarDualityInput A R S i :=
  interiorPlanarDualityInputOfDeletionComplementLaws R S A i
    (canonicalRectangleTreeComplementLaw hR hS) hDeletion
end SquareMaximality.Dual
