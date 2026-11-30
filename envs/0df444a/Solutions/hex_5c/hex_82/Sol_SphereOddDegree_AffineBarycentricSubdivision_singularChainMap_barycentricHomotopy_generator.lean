-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricHomotopy_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:36.40913+00:00
-- url     : https://prove2.me/submissions/7a2d3b8a-dc46-4707-8bb0-76f83c73ec84

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Theorems.hex_43.hex_2f.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_comp
import Theorems.hex_8d.hex_ff.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopyLinearMap_apply_generator


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f (n + 1)).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ))
      = (barycentricSubdivisionHomotopyLinearMap R Y n).hom
          (chainGenerator R Y n (pushSimplex f n σ)) := by
  rw [barycentricSubdivisionHomotopyLinearMap_apply_generator,
      barycentricSubdivisionHomotopyLinearMap_apply_generator,
      ← ModuleCat.comp_apply, ← singularChainMap_comp]
  congr 2
end SphereOddDegree.AffineBarycentricSubdivision
