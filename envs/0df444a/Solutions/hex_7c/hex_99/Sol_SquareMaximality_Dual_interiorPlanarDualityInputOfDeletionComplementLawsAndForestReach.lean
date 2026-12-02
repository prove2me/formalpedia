-- Prove2me | solution 1 for SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:02.426769+00:00
-- url     : https://prove2.me/submissions/3c4d7005-6575-45eb-a17b-344211dd88e4

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction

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
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i))
    (hForest : ∀ j, (rectangleDual (R + 1) (S + 1)).IsEdgeForest
      (interiorEventBlock R S A i j))
    (hReach : ∀ j,
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (interiorEventBlock R S A i j :
          Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (vacancyDualEdges (canonicalInteriorPrimal R S A i) :
          Set (RectangleEdge (R + 1) (S + 1)))).Reachable) :
    InteriorPlanarDualityInput A R S i where
  rectangleTreeCount :=
    rectangleDual_spanningTreeCount_eq_tauRect_of_complementLaw
      R S hRectangle
  containmentTreeCount j :=
    containmentCount_eq_tau_of_vacancyDeletionTreeEquiv
      R S (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)
      (interiorEventBlock R S A i j) (hForest j) (hReach j) hDeletion
end SquareMaximality.Dual
