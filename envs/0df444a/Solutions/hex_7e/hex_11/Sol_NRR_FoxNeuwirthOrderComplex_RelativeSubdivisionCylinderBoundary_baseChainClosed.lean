-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.baseChainClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:42.196204+00:00
-- url     : https://prove2.me/submissions/8055515a-40d5-43f9-9b2c-05f47764fc82

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Theorems.hex_eb.hex_a3.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_fullBoundaryPairing_eq_base_of_closed
import Theorems.hex_b4.hex_6d.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_recursive_side_side_zero
import Theorems.hex_65.hex_60.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_lowerPairing_tupleBoundaryWeight
import Theorems.hex_f9.hex_d4.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_upperPairing_tupleBoundaryWeight
import Theorems.hex_c0.hex_d1.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_sidePairing_tupleBoundaryWeight
import Theorems.hex_6a.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_neg_weighted_sidePairing_eq_recursive_side_side
import Theorems.hex_f1.hex_2a.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_Oriented_baseFacetPairing_succ
import Theorems.hex_13.hex_16.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_Oriented_baseFacetPairing_zero


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
theorem _root_.solution
    (R : Type) [CommRing R] : ∀ d : Nat, BaseChainClosed R d := by
  intro d
  induction d with
  | zero => trivial
  | succ d ih =>
      change ∀ W : (Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R,
        RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing R (d + 1)
          (tupleBoundaryWeight (d + 1) W) = 0
      intro W
      rw [RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing_succ]
      rw [lowerPairing_tupleBoundaryWeight, upperPairing_tupleBoundaryWeight,
        sidePairing_tupleBoundaryWeight]
      have hfull (k : Fin (d + 2)) :
          fullBoundaryPairing R d (fun v => W (sideTuple d k v)) =
            RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing R d
              (fun v => W (sideTuple d k v)) := by
        rw [fullBoundaryPairing_eq_base_of_closed R d ih]
        rfl
      simp_rw [hfull]
      cases d with
      | zero =>
          simp_rw [RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing_zero,
            mul_add, Finset.sum_add_distrib]
          ring
      | succ n =>
          calc
            _ = -(∑ k : Fin (n + 3), SimplicialChain.faceSign k *
                RelativeSubdivisionCylinderCombinatorics.Oriented.sidePairing R n
                  (fun v => W (sideTuple (n + 1) k v))) := by
                simp_rw [RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetPairing_succ,
                  mul_add, Finset.sum_add_distrib]
                ring
            _ = ∑ k : Fin (n + 3), SimplicialChain.faceSign k *
                ∑ l : Fin (n + 2), SimplicialChain.faceSign l *
                  ∑ q : RelativeSubdivisionCylinderCombinatorics.Cell n,
                    RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient R n q *
                      W (fun i => RelativeSubdivisionCylinderCombinatorics.sidePoint (n + 1) k
                        (RelativeSubdivisionCylinderCombinatorics.sidePoint n l
                          (RelativeSubdivisionCylinderCombinatorics.vertex n q i))) :=
              neg_weighted_sidePairing_eq_recursive_side_side R n W
            _ = 0 := recursive_side_side_zero R n W
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
