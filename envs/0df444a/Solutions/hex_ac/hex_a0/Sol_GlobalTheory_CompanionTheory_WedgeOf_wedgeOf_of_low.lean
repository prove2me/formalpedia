-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WedgeOf.wedgeOf_of_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:07.739271+00:00
-- url     : https://prove2.me/submissions/8098a926-aee5-43e9-ac15-7135ee366ad8

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
import Definitions.hex_af.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupVanishingAntisymmetricCrossStatement
import Definitions.hex_97.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyInclusionTensorInjectiveStatement
import Definitions.hex_fb.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishingStatement
import Definitions.hex_d0.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeOfSymmetricTensorZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorSquareVectorBundleRankStatement
import Definitions.hex_22.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveOfSurjectiveSameRankStatement
import Definitions.hex_d7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTSurjective
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_CompanionTheory_WedgeOf_wedgeT_surjective
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_88.hex_64.Thm_GlobalTheory_CompanionTheory_WedgeOf_iotaQ_injective
import Theorems.hex_36.hex_ce.Thm_GlobalTheory_CompanionTheory_WedgeOf_wedgeT_tmul
import Theorems.hex_26.hex_1b.Thm_GlobalTheory_T_bijective_of_surjective_same_rank
import Theorems.hex_87.hex_b2.Thm_GlobalTheory_T_cross_product_kernel_quotient_vanishing
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_T_cup_vanishing_antisymmetric_cross
import Theorems.hex_61.hex_f9.Thm_GlobalTheory_T_exterior_square_vector_bundle_rank
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_T_first_cohomology_inclusion_tensor_injective
import Theorems.hex_59.hex_c2.Thm_GlobalTheory_T_wedge_of_symmetric_tensor_zero
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeOf
namespace GlobalTheory.CompanionTheory.WedgeOf
theorem _root_.solution : LowSt → WedgeOfSt := by
  intro hL R _ P _ _ F g hH hV hBC hV2 hspan
  have : Finite Pᵒᵖ := Finite.of_injective unop unop_injective
  have hV' := hV
  obtain ⟨hf, hp, -⟩ := hV'
  have hκ : Function.Surjective (TensorProduct.lift (cup F)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1 ⊗ₜ x.2, rfl⟩
  have hinj : Function.Injective (TensorProduct.map (iotaQ F) (iotaQ F)) := by
    have e : TensorProduct.map (iotaQ F) (iotaQ F) =
        ((iotaQ F).lTensor (QC F)) ∘ₗ ((iotaQ F).rTensor (H1 F)) := by
      rw [LinearMap.lTensor_comp_rTensor]
    rw [e, LinearMap.coe_comp]
    exact (GlobalTheory.T.first_cohomology_inclusion_tensor_injective R _ F hBC (QC F)).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ (iotaQ_injective F))
  have hker : LinearMap.ker (TensorProduct.lift (cup F)) ≤ LinearMap.ker (wedgeT (R := R) (H1 F)) := by
    intro t ht
    have h1 := GlobalTheory.T.cup_vanishing_antisymmetric_cross hL R _ F hH t ht
    have h2 := GlobalTheory.T.cross_product_kernel_quotient_vanishing R _ F _ h1
    have h3 := hinj (h2.trans (map_zero _).symm)
    exact GlobalTheory.T.wedge_of_symmetric_tensor_zero R _ t h3
  let s : H2 F →ₗ[R] ⋀[R]^2 (H1 F) :=
    (LinearMap.ker (TensorProduct.lift (cup F))).liftQ (wedgeT (R := R) (H1 F)) hker ∘ₗ
      (LinearMap.quotKerEquivOfSurjective _ hκ).symm.toLinearMap
  have hs : ∀ t, s (TensorProduct.lift (cup F) t) = wedgeT (R := R) (H1 F) t := by
    intro t
    have : (LinearMap.quotKerEquivOfSurjective _ hκ).symm (TensorProduct.lift (cup F) t) =
        Submodule.Quotient.mk t := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [s, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  have hsurj : Function.Surjective s := fun y ↦ by
    obtain ⟨t, rfl⟩ := wedgeT_surjective R (H1 F) y
    exact ⟨_, hs t⟩
  have hb := GlobalTheory.T.bijective_of_surjective_same_rank R _ _ _ hV2 (GlobalTheory.T.exterior_square_vector_bundle_rank R _ g hV) s hsurj
  refine ⟨(LinearEquiv.ofBijective s hb).symm, fun a b ↦ ?_⟩
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  have := hs (a ⊗ₜ b)
  rw [wedgeT_tmul] at this
  exact this.symm
end GlobalTheory.CompanionTheory.WedgeOf
