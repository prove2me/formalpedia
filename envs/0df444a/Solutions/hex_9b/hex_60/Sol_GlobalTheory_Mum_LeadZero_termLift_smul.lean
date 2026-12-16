-- Prove2me | solution 1 for GlobalTheory.Mum.LeadZero.termLift_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:50.067985+00:00
-- url     : https://prove2.me/submissions/27509574-10bb-4be2-b01b-5fb3b05209ef

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplierPowerUnitConstant
import Definitions.hex_af.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorMultiplierPower
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullback
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecScalIffPullAb
import Definitions.hex_43.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZeroOfIsAffineOpen
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_a4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtSectionUniformised
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionExpansionWeightZeroCoefficient
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_71.hex_ee.Thm_GlobalTheory_AddCoeff_gs_scal
import Theorems.hex_a2.hex_56.Thm_GlobalTheory_Algebraise_gs_scal
import Theorems.hex_80.hex_41.Thm_GlobalTheory_BoxFamScalar_gs_scal
import Theorems.hex_56.hex_16.Thm_GlobalTheory_ConstFam_trF_prB
import Theorems.hex_1b.hex_88.Thm_GlobalTheory_ConvFE_gs_scal
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_Cris_SqExt_val_pull
import Theorems.hex_15.hex_f8.Thm_GlobalTheory_EndOnTorsion_IsLocus_exists_sec
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_ExpansionSingleValued_gs_scal
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_55.hex_48.Thm_GlobalTheory_HolSecAlg_exists_sec
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_IntFam_TermLift_formEq
import Theorems.hex_24.hex_85.Thm_GlobalTheory_IntFam_TermLift_prB_gB
import Theorems.hex_36.hex_14.Thm_GlobalTheory_IntFam_TermLift_trF_prB
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_IntegralCombination_sval_pullAb
import Theorems.hex_57.hex_7b.Thm_GlobalTheory_LevelExpansion_formEq
import Theorems.hex_54.hex_aa.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_sec
import Theorems.hex_8c.hex_24.Thm_GlobalTheory_ObjDesc_exists_sec
import Theorems.hex_9a.hex_05.Thm_GlobalTheory_PsiInt_gs_scal
import Theorems.hex_39.hex_db.Thm_GlobalTheory_QBox_gs_scal
import Theorems.hex_a0.hex_ab.Thm_GlobalTheory_RatioVal_gs_scal
import Theorems.hex_9c.hex_c0.Thm_GlobalTheory_ThetaBundleSym_exists_sec
import Theorems.hex_d3.hex_04.Thm_GlobalTheory_ThetaObjPull_exists_sec
import Theorems.hex_2b.hex_04.Thm_GlobalTheory_TranslMove_secRel_iff
import Theorems.hex_84.hex_bc.Thm_GlobalTheory_UU_ExpExt_gs_scal
import Theorems.hex_42.hex_0e.Thm_GlobalTheory_UU_ExpFrac_gs_scal
import Theorems.hex_88.hex_27.Thm_GlobalTheory_UU_ExpTotal_gs_scal
import Theorems.hex_41.hex_09.Thm_GlobalTheory_UU_ShiftExp_gs_scal
import Theorems.hex_28.hex_ac.Thm_GlobalTheory_UU_TorMul_gs_scal
import Theorems.hex_92.hex_6d.Thm_GlobalTheory_UU_Transl_gs_scal
import Theorems.hex_17.hex_14.Thm_GlobalTheory_UU_Weight_gs_scal
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_VolFin_exists_sec
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_56.hex_2f.Thm_GlobalTheory_ZH_IntegralSum_gs_scal
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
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
import Theorems.hex_8c.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_trF_prB
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LeadZero
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH.AdaptedSpan GlobalTheory.IntegralCombination GlobalTheory.PullbackValuation
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.UU GlobalTheory.IntFam GlobalTheory.IntFam.TermLift Formalism.L2.Pj
namespace GlobalTheory.Mum.LeadZero
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (k : ℕ) (α mu : D.X)
    (u₀ : LB.Gen (LB.LinComb D.P.L (deltaφT D (α + k • mu) α (toUnit (𝟙_ _) ≫ D.c mu)) (DegPre.deltaε k))) (a : R),
    u₀.IsGen → (∀ (u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D (FractionRing R) k α mu) (DegPre.deltaε k))), u.IsGen →
        LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D (FractionRing R)).left)
          (DegPre.famMult D (FractionRing R) k mu α) →
        ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D (FractionRing R)).left) (z : Z) (J), Good D.P.L z J →
          (val u r z J).val = gs r z ⊤ (scal (DegPre.BF D (FractionRing R)).hom a) *
            (val u₀ (r ≫ (toUnit (TF (R := R) (FractionRing R)) ▷ D.P.A).left) z J).val) →
    ∀ (σ : SecAb D k α) (Φ : Fam D (FractionRing R) k), Φ.s α = pullAb D (FractionRing R) k α σ →
      ∃ f : SecAb D k (α + k • mu), pullAb D (FractionRing R) k (α + k • mu) (a • f) = Φ.s (α + k • mu) := by
  intro R _ _ D k α mu u₀ a hu₀ hrel σ Φ hΦ
  have hL := D.P.isLB
  have hG : GlobalFnsSt := GlobalTheory.allSixLaws.1.globalFns
  obtain ⟨t, ht⟩ := exists_sec hL (formEq D k α mu)
    (pullMulSec σ (trB D mu).left (LB.pullGen D.P.L _ _ u₀ (gB D).left) (pullGen_isGen _ _ _ _ hu₀ _))
  refine ⟨(show SecAb D k (α + k • mu) from t), GlobalTheory.FieldBaseChange.sec_ext' hL fun y J hJ => ?_⟩
  obtain ⟨⟨u, hu, hc⟩, -⟩ := gen_fe (D := D) (F := FractionRing R) hG k mu α
  have e₁ := (secRel_iff hL _ _ _ _ _ _ _ _ _ u).1 (Φ.fe mu α u hu hc) _ (𝟙 _) y J hJ
  have e₂ := hrel u hu hc _ (𝟙 _) y J hJ
  rw [e₁, e₂, hΦ, sval_pullAb _ _ _ _ hJ, sval_pullAb _ _ _ _ hJ, GlobalTheory.FieldBaseChange.sval_smul' hJ,
    ht _ _ y J hJ]
  erw [sval_pullMulSec σ (trB D mu).left (LB.pullGen D.P.L _ _ u₀ (gB D).left) (pullGen_isGen _ _ _ _ hu₀ _)
    (𝟙 _ ≫ (DegPre.prB D (FractionRing R)).left) y hJ]
  rw [val_pull hJ, GlobalTheory.FieldBaseChange.gs_scal]
  have m₁ : (𝟙 _ ≫ (DegPre.prB D (FractionRing R)).left) ≫ (trB D mu).left =
      (𝟙 _ ≫ (DegPre.trF D (FractionRing R) mu).left) ≫ (DegPre.prB D (FractionRing R)).left := by
    rw [Category.id_comp, Category.id_comp, ← Over.comp_left, ← Over.comp_left, trF_prB]
  have m₂ : (𝟙 _ ≫ (DegPre.prB D (FractionRing R)).left) ≫ (gB D).left =
      𝟙 _ ≫ (toUnit (TF (R := R) (FractionRing R)) ▷ D.P.A).left := by
    rw [Category.id_comp, Category.id_comp, ← Over.comp_left, prB_gB]
  have m₃ : (𝟙 _ ≫ (DegPre.prB D (FractionRing R)).left) ≫ D.P.A.hom = 𝟙 _ ≫ (DegPre.BF D (FractionRing R)).hom := by
    rw [Category.assoc, Over.w]
  rw [m₁, m₂, m₃]
  ring
end GlobalTheory.Mum.LeadZero
