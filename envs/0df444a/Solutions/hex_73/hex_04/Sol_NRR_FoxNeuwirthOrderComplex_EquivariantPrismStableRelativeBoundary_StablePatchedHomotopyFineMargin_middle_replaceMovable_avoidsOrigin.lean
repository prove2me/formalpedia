-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.middle_replaceMovable_avoidsOrigin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:59.387331+00:00
-- url     : https://prove2.me/submissions/c15758b9-e51f-4968-9661-ef4a469cd1cb

import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Theorems.hex_24.hex_f9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_avoidsOrigin_of_assignmentClose_half_margin

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StablePatchedHomotopyBoundary
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open RelativeCollarMiddlePrism
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {G₀ G₁ : ZeroFreeMap hp} (K : ZeroFreeHomotopy hp G₀ G₁)
    {margin : Real} (hmargin : 0 < margin)
    (hbase : LocalAffineCoordinateNormMargin hp
      (RelativeCollarMiddlePrism.cellSystem hp N L)
      (middleHomotopyAssignment hp N L K) margin)
    (move : MovableParameter hp (RelativeCollarMiddlePrism.cellSystem hp N L) → Real)
    (hclose : AssignmentClose
      (replaceMovable hp (RelativeCollarMiddlePrism.cellSystem hp N L)
        (middleHomotopyAssignment hp N L K) move)
      (middleHomotopyAssignment hp N L K) (margin / 2)) :
    ∀ q : PrismCell hp N L,
      AvoidsOrigin
        (localVertexMap hp (RelativeCollarMiddlePrism.cellSystem hp N L)
          (replaceMovable hp (RelativeCollarMiddlePrism.cellSystem hp N L)
            (middleHomotopyAssignment hp N L K) move) q) :=
  avoidsOrigin_of_assignmentClose_half_margin hp
    (RelativeCollarMiddlePrism.cellSystem hp N L)
    (middleHomotopyAssignment hp N L K)
    (replaceMovable hp (RelativeCollarMiddlePrism.cellSystem hp N L)
      (middleHomotopyAssignment hp N L K) move)
    hmargin hbase hclose
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
