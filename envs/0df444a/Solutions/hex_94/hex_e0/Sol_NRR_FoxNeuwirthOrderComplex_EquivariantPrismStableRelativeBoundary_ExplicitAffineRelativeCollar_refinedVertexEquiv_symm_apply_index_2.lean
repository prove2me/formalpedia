-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.refinedVertexEquiv_symm_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:10.467725+00:00
-- url     : https://prove2.me/submissions/6bf98862-6a46-457a-b352-80bbd2b4e8bc

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
theorem solution
    (hp : Nat.Prime p) (i : Fin p) :
    (refinedVertexEquiv hp).symm (refinedVertexIndex hp i) = i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
