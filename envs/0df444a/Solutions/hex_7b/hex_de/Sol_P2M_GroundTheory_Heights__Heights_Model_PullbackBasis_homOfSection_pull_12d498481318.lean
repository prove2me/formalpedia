-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_pull_12d498481318
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:07:31.344459+00:00
-- url     : https://prove2.me/submissions/48bb1ad4-690f-4f94-8b4e-64eae9df4dc0

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_0c.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
import Theorems.hex_84.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec
import Theorems.hex_e2.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_34.hex_44.Thm_GroundTheory_Arith_SchemeCoh_pullbackUnitApp_naturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
variable {T Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (g : T ⟶ Z) (M : Z.Modules) (t : Γ(M, ⊤))
    (hW : ⊤ ≤ g ⁻¹ᵁ (⊤ : Z.Opens)) :
    homOfSection ((Scheme.Modules.pullback g).obj M) hW (pullSectionOn g M ⊤ t) =
      (pullbackStructureIso g).inv ≫ (Scheme.Modules.pullback g).map (homOfSection M le_rfl t) := by
  refine unit_hom_ext hW ?_
  have e1 : (homOfSection ((Scheme.Modules.pullback g).obj M) hW (pullSectionOn g M ⊤ t)).app _
      (unitFn _ 1) = pullSectionOn g M ⊤ t := by
    have hid : homOfLE (le_top.trans hW : g ⁻¹ᵁ (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) = 𝟙 _ := rfl
    rw [homOfSection_app, one_smul, hid, op_id, CategoryTheory.Functor.map_id]
    rfl
  have e3 : (homOfSection M le_rfl t).app ⊤ (unitFn ⊤ 1) = t := by
    rw [homOfSection_app, one_smul]
    simp
  rw [e1, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackStructureIso_inv_one,
    GroundTheory.Arith.SchemeCoh.pullbackUnitApp_naturality, e3]
  rfl
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
