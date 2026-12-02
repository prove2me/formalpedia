-- Prove2me | solution 1 for SquareMaximality.Dual.CanonicalVacancyDeletionTreeEquivs.interiorPlanarDuality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:03:11.163138+00:00
-- url     : https://prove2.me/submissions/4bcad5ef-2a7e-42c2-9909-3956072d7f9a

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Theorems.hex_71.hex_91.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfVacancyDeletionTreeEquiv

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace SquareMaximality.Dual
namespace CanonicalVacancyDeletionTreeEquivs
theorem _root_.solution
    {A : Finset Point} {R S : ℕ}
    (d : CanonicalVacancyDeletionTreeEquivs A R S)
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorPlanarDualityInput A R S i :=
  interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
    R S A hR hS i (d.interior i)
end CanonicalVacancyDeletionTreeEquivs
end SquareMaximality.Dual
