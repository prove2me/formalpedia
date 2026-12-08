-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.refinedVertexEquiv_symm_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:06:21.031616+00:00
-- url     : https://prove2.me/submissions/211801f0-b1a6-40ae-b1fa-7e828b243f1d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold refinedVertexEquiv; try unfold symm; try unfold refinedVertexIndex; first | rfl | omega | ring | norm_num | simp_all | grind)
