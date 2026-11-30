-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.expandedBarycentricBoundaryCancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:48.369044+00:00
-- url     : https://prove2.me/submissions/76d3452d-d651-4119-a929-83c39cc723b3

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Theorems.hex_08.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_sum_eq_zero
import Theorems.hex_49.hex_fc.Thm_SphereOddDegree_AffineBarycentricSubdivision_last_faces_sum_eq_subdiv_boundary
import Theorems.hex_10.hex_3b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator
import Theorems.hex_af.hex_56.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_chainGenerator_formula


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionGenerator R X (n + 1) σ)
      = (barycentricSubdivisionLinearMap R X n).hom
          ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by
  -- Expand the left-hand side: `∂` of the subdivision over all permutations.
  have hLHS : (singularBoundary R X n).hom (barycentricSubdivisionGenerator R X (n + 1) σ)
      = ∑ π : Equiv.Perm (Fin (n + 2)), ∑ i : Fin (n + 2),
          permSignCoeff R π •
            ((-1 : R) ^ i.val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n i (barycentricSubdivSimplex X (n + 1) π σ))) := by
    rw [barycentricSubdivisionGenerator, map_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [map_smul, singularBoundary_chainGenerator_formula, Finset.smul_sum]
  -- Expand the right-hand side: subdivision of the boundary.
  have hRHS : (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ))
      = ∑ i : Fin (n + 2),
          (-1 : R) ^ i.val •
            barycentricSubdivisionGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by
    rw [singularBoundary_chainGenerator_formula, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, barycentricSubdivisionLinearMap_generator]
  rw [hLHS, hRHS]
  -- Split the inner face sum into internal faces and the last face.
  have hsplit : ∀ π : Equiv.Perm (Fin (n + 2)),
      (∑ i : Fin (n + 2),
          permSignCoeff R π •
            ((-1 : R) ^ i.val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n i (barycentricSubdivSimplex X (n + 1) π σ))))
        = (∑ i : Fin (n + 1),
            permSignCoeff R π •
              ((-1 : R) ^ (Fin.castSucc i).val •
                chainGenerator R X n
                  (AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
                    (barycentricSubdivSimplex X (n + 1) π σ))))
          + permSignCoeff R π •
              ((-1 : R) ^ (Fin.last (n + 1)).val •
                chainGenerator R X n
                  (AlexanderWhitney.faceSimplex X n (Fin.last (n + 1))
                    (barycentricSubdivSimplex X (n + 1) π σ))) :=
    fun π => Fin.sum_univ_castSucc _
  rw [Finset.sum_congr rfl (fun π (_ : π ∈ Finset.univ) => hsplit π), Finset.sum_add_distrib,
    internal_faces_sum_eq_zero, zero_add, last_faces_sum_eq_subdiv_boundary]
end SphereOddDegree.AffineBarycentricSubdivision
