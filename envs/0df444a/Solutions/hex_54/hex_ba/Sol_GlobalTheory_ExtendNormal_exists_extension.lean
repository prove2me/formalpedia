-- Prove2me | solution 1 for GlobalTheory.ExtendNormal.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:39:08.043927+00:00
-- url     : https://prove2.me/submissions/e41deecf-65e9-45b5-9e37-d729cb9bd5df

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDomainOfIsIntegrallyClosedOfIsReduced
import Definitions.hex_a8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOverNormalQuasiProjectiveBase
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_ExtendNormal_glue
import Theorems.hex_b0.hex_64.Thm_GlobalTheory_ExtendNormal_exists_extension_nhds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_2a.hex_8a.Thm_GlobalTheory_FiniteSubsetsInAffineOpens_of_isQProjOver
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_00.hex_bb.Thm_GlobalTheory_OrbitsInAffineOpens_of_isQProjOver
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_76.hex_db.Thm_GlobalTheory_TorusQuotLift_exists_isAffineOpen
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f0.hex_4a.Thm_GlobalTheory_ZM_isSeparated_finiteType_of_isQProjOver
import Theorems.hex_f5.hex_1e.Thm_GlobalTheory_isDomain_of_isIntegrallyClosed_of_isReduced
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.ExtendNormal
namespace GlobalTheory.ExtendNormal
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (Y₀ Y X : Scheme.{0}) (i : Y₀ ⟶ Y) (σ : Y ⟶ Sp R) (τ : X ⟶ Sp R) (t₀ : Y₀ ⟶ X), IsOpenImmersion i → IsDominant i → IsLocallyNoetherian Y → IsReduced Y → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) → IsQProjOver τ → i ≫ σ = t₀ ≫ τ → (∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (y : Sp V ⟶ Y) (x : Sp K ⟶ Y₀), spMap (algebraMap V K) ≫ y = x ≫ i → ∃ z : Sp V ⟶ X, spMap (algebraMap V K) ≫ z = x ≫ t₀) → (∀ y : Y, {z : X | ∃ (V K : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : Field K) (_ : Algebra V K) (_ : IsFractionRing V K) (y' : Sp V ⟶ Y) (z' : Sp V ⟶ X) (x : Sp K ⟶ Y₀), spMap (algebraMap V K) ≫ y' = x ≫ i ∧ spMap (algebraMap V K) ≫ z' = x ≫ t₀ ∧ y' (IsLocalRing.closedPoint V) = y ∧ z' (IsLocalRing.closedPoint V) = z}.Finite) → ∃ t : Y ⟶ X, i ≫ t = t₀ ∧ t ≫ τ = σ := by
  intro R _ _ Y₀ Y X i σ τ t₀ hi hd hY hred hint hq hc hval hqf
  obtain ⟨hsep, hlft, -⟩ := GlobalTheory.ZM.isSeparated_finiteType_of_isQProjOver hq
  have hfin := GlobalTheory.FiniteSubsetsInAffineOpens.of_isQProjOver hq
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from τ]; infer_instance⟩
  obtain ⟨t, ht⟩ := glue i t₀ fun y => by
    have := hint y
    have : IsDomain (Y.presheaf.stalk y) := GlobalTheory.isDomain_of_isIntegrallyClosed_of_isReduced _ (hint y)
    obtain ⟨W, hW, hSW⟩ := hfin.exists_isAffineOpen _ (hqf y)
    exact exists_extension_nhds i σ τ t₀ hc y hW fun V K _ _ _ _ _ _ y' x hx hy => by
      obtain ⟨z, hz⟩ := hval V K y' x hx
      exact ⟨z, hz, hSW ⟨V, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, y', z, x, hx, hz, hy, rfl⟩⟩
  refine ⟨t, ht, ext_of_isDominant i ?_⟩
  rw [reassoc_of% ht, hc]
end GlobalTheory.ExtendNormal
