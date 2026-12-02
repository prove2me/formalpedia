-- Prove2me | solution 1 for SquareMaximality.Dual.interiorPlanarDualityOfInteriorDeletion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:03:40.07794+00:00
-- url     : https://prove2.me/submissions/c83a591a-ba79-49d3-9fc3-837251fd9d61

import Definitions.hex_f0.hex_68.Def_SquareMaximality_Dual_PlanarMinorConstruction
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Theorems.hex_71.hex_91.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfVacancyDeletionTreeEquiv


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {A : Finset Point}
    (hInterior : ∀ i, VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i))
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorPlanarDualityInput A R S i :=
  interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
    R S A hR hS i (hInterior i)
end SquareMaximality.Dual
