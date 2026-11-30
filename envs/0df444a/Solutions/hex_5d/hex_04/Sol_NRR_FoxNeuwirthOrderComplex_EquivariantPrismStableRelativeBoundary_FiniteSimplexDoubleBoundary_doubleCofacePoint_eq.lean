-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.doubleCofacePoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:56.619288+00:00
-- url     : https://prove2.me/submissions/09935289-5ad0-429c-823d-4412fb91acb2

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Theorems.hex_61.hex_1c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_FiniteSimplexDoubleBoundary_double_succAbove_eq
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
theorem _root_.solution
    (n : Nat) (a b : Fin (n + 3)) (hab : a ≠ b) :
    (fun x : Delta n =>
      cofacePoint (n + 1) a (cofacePoint n (deletedIndex a b hab) x)) =
    fun x : Delta n =>
      cofacePoint (n + 1) b (cofacePoint n (deletedIndex b a hab.symm) x) := by
  funext x
  unfold cofacePoint
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  have hcomp :
      a.succAbove ∘ (deletedIndex a b hab).succAbove =
        b.succAbove ∘ (deletedIndex b a hab.symm).succAbove := by
    funext i
    exact congrFun (double_succAbove_eq n a b hab) i
  rw [hcomp]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
