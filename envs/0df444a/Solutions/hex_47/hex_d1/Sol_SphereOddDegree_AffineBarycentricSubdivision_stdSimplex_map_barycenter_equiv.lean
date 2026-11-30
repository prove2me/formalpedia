-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.stdSimplex_map_barycenter_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:42.534212+00:00
-- url     : https://prove2.me/submissions/f28fb8d5-bb24-4e87-9117-edd412646122

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (e : X ≃ Y) [Nonempty X] [Nonempty Y] :
    stdSimplex.map (S := ℝ) (X := X) (Y := Y) e
        (stdSimplex.barycenter (X := X) (𝕜 := ℝ))
      = stdSimplex.barycenter (X := Y) (𝕜 := ℝ) := by
  classical
  apply stdSimplex.ext
  funext y
  -- `stdSimplex.map` is `FunOnFinite.linearMap`; for an equivalence each fiber
  -- has exactly one point, namely `e.symm y`.
  convert congr_arg ( fun f => f y ) ( stdSimplex.map_coe e stdSimplex.barycenter ) using 1 ; simp +decide [ stdSimplex.barycenter ];
  simp +decide [ FunOnFinite.linearMap, Fintype.card_congr e ];
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
