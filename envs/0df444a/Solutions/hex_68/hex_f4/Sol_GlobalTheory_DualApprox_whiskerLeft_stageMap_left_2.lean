-- Prove2me | solution 2 for GlobalTheory.DualApprox.whiskerLeft_stageMap_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:11:14.218866+00:00
-- url     : https://prove2.me/submissions/ad8e36bf-3da8-448e-883d-d3a0d778deec

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffine
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualApprox
variable (R : Type) [CommRing R]
variable {R}
variable (R) (C : Type) [CommRing C] [Algebra R C]
variable {R C}
theorem solution (X : Over (Sp R)) {s t : Finset C} (h : s ⊆ t) :
    (X ◁ stageMap h).left = Spread.bcMap X.hom (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr h))) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stageMap; try unfold left; try unfold Spread.bcMap; first | rfl | ring | abel | norm_num | simp_all | grind)
