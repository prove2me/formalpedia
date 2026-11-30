-- Prove2me | solution 1 for SphereOddDegree.subH0aug_natural_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:26.148999+00:00
-- url     : https://prove2.me/submissions/f73688ef-5397-4753-bd65-6f8ce94fab0c

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Theorems.hex_d8.hex_99.Thm_SphereOddDegree_H0aug_natural
import Theorems.hex_af.hex_12.Thm_SphereOddDegree_subChainCorestrict_inclusion_square

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫ subH0aug X T
      = subH0aug X S := by
  have h_sq := subChainCorestrict_inclusion_square X S T h
  unfold subH0aug
  rw [← cancel_epi (subspaceHomologyIso S 0).inv]
  rw [← Category.assoc (subspaceHomologyIso S 0).inv]
  have h_inv_S : (subspaceHomologyIso S 0).inv = HomologicalComplex.homologyMap (subChainCorestrict ℤ X S) 0 := rfl
  have h_inv_T : (subspaceHomologyIso T 0).inv = HomologicalComplex.homologyMap (subChainCorestrict ℤ X T) 0 := rfl
  rw [h_inv_S, ← HomologicalComplex.homologyMap_comp, h_sq]
  rw [HomologicalComplex.homologyMap_comp, Category.assoc, ← h_inv_T, Iso.inv_hom_id_assoc]
  rw [← h_inv_S, Iso.inv_hom_id_assoc]
  exact H0aug_natural (setInclusionTopCat X S T h)
end SphereOddDegree
