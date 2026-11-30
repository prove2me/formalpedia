-- Prove2me | solution 1 for SphereOddDegree.subChainCorestrict_inclusion_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:52.09213+00:00
-- url     : https://prove2.me/submissions/c11aabc9-2975-4e31-9b8f-0e9fe80261fb

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Theorems.hex_00.hex_b4.Thm_SphereOddDegree_setInclusionTopCat_comp_sInclusion
import Theorems.hex_43.hex_2f.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_comp
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    subChainCorestrict ℤ X S ≫ subChainInclusion S T h
      = singularChainℤ.map (setInclusionTopCat X S T h) ≫ subChainCorestrict ℤ X T := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  show (singularChainMap ℤ (sInclusion S) n).hom c =
       (singularChainMap ℤ (sInclusion T) n).hom ((singularChainMap ℤ (setInclusionTopCat X S T h) n).hom c)
  have h_comp := singularChainMap_comp ℤ (setInclusionTopCat X S T h) (sInclusion T) n
  have key := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h_comp) c
  erw [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [setInclusionTopCat_comp_sInclusion] at key
  exact key
end SphereOddDegree
