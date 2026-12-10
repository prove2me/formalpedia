-- Prove2me | solution 1 for GlobalTheory.GenericDescent.exists_generic_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:22:26.10724+00:00
-- url     : https://prove2.me/submissions/91466d8a-cd9c-468f-beb3-663c7ee42f5e

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_f7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenImmersionCompStructureEqGeneric
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotIsGaloisCoverTrivial
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbedding
import Theorems.hex_72.hex_5a.Thm_GlobalTheory_GenericDescent_exists_descent_of_galois
import Theorems.hex_7d.hex_b7.Thm_GlobalTheory_GenericDescent_exists_normal_coeff
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_GenericDescent_exists_genericMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_LinDescent_exists_descent_of_galois
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_89.hex_da.Thm_GlobalTheory_ZM_DwModel_isGaloisCover_field
import Theorems.hex_9c.hex_8a.Thm_GlobalTheory_isNormalScheme_genericFibre
import Theorems.hex_7a.hex_62.Thm_GlobalTheory_isPullback_genericFibre_of_isFinite
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.ZM
open GlobalTheory GlobalTheory.GenericDescent
namespace GlobalTheory.GenericDescent
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (Z : ∀ c : Coeff l, Model Xo c (algebraMap (𝓞 c.F) c.F)) (BD : ∀ c, EffCartierData (Z c).X) (φ : InvFun (𝓞 E)) (m : ℕ), PolMapSt → IsTwInv H φ → (∀ c, IsPol φ m (Z c) (BD c)) → ∀ c : Coeff l, ∃ (XK : Scheme.{0}) (sK : XK ⟶ Sp (KA l)) (jK : Xo.X ⟶ XK) (e : pullback (Z c).s (spMap (algebraMap (𝓞 c.F) c.F)) ⟶ XK), IsOpenImmersion jK ∧ jK ≫ sK = Xo.s ∧ IsPullback e (pullback.snd _ _) sK (spMap (IntermediateField.inclusion c.le).toRingHom) ∧ (Z c).jQ ≫ e = pullback.fst _ _ ≫ jK ∧ ∀ (T : Scheme.{0}) [T.IsSeparated] (g : pullback (Z c).s (spMap (algebraMap (𝓞 c.F) c.F)) ⟶ T) (g₀ : Xo.X ⟶ T), (Z c).jQ ≫ g = pullback.fst _ _ ≫ g₀ → ∃ h : XK ⟶ T, e ≫ h = g ∧ jK ≫ h = g₀ := by
  intro E _ _ _ H D l Xo Z BD φ m hM htw hpol c
  obtain ⟨c', hle, hn⟩ := exists_normal_coeff c
  have := c.fin
  have := c'.fin
  letI aK : Algebra (KA l) c.F := (IntermediateField.inclusion c.le).toRingHom.toAlgebra
  letI aK' : Algebra (KA l) c'.F := (IntermediateField.inclusion c'.le).toRingHom.toAlgebra
  letI aF : Algebra c.F c'.F := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (KA l) c.F c'.F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ (KA l) c'.F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ c.F c'.F := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (KA l) c'.F := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : FiniteDimensional c.F c'.F := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : IsGalois ℚ c'.F := ⟨⟩
  have : IsGalois (KA l) c'.F := IsGalois.tower_top_of_isGalois ℚ (KA l) c'.F
  have hsm : Smooth (spMap (algebraMap c.F c'.F)) := by
    have : Algebra.FormallyEtale c.F c'.F := Algebra.FormallyEtale.of_isSeparable _ _
    have : Algebra.FinitePresentation c.F c'.F := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have hc := DwModel.isGaloisCover_field (KA l) c'.F
  have hcomp : spMap (algebraMap c.F c'.F) ≫ spMap (algebraMap (KA l) c.F) = spMap (algebraMap (KA l) c'.F) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

  let r : (c'.F ≃ₐ[KA l] c'.F) → (Xo.XF c' ⟶ Xo.XF c') := fun a =>
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap (a : c'.F →+* c'.F)) (by
      rw [Category.assoc]
      exact pullback.condition.trans (congrArg (_ ≫ ·) (hc.inv a).symm))
  have hr₁ : ∀ a, r a ≫ pullback.fst _ _ = pullback.fst _ _ := fun a => pullback.lift_fst _ _ _
  have hr₂ : ∀ a, r a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (a : c'.F →+* c'.F) :=
    fun a => pullback.lift_snd _ _ _
  let rc : Xo.XF c' ⟶ Xo.XF c := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap (algebraMap c.F c'.F)) (by
    rw [Category.assoc]
    exact pullback.condition.trans (congrArg (_ ≫ ·) hcomp.symm))
  have hrc₁ : rc ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hrc₂ : rc ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (algebraMap c.F c'.F) := pullback.lift_snd _ _ _
  choose π hπ ρ hρf hρ₁ hρ₂ hρj using fun a : c'.F ≃ₐ[KA l] c'.F => exists_genericMap hM (Z c') (Z c') (BD c') (BD c') htw (hpol c') (hpol c')
    (a : c'.F →+* c'.F) (r a) (hr₁ a) (hr₂ a)
  obtain ⟨πc, hπc, q, hfin, hq₁, hq₂, hqj⟩ := exists_genericMap hM (Z c') (Z c) (BD c') (BD c) htw (hpol c') (hpol c)
    (algebraMap c.F c'.F) rc hrc₁ hrc₂

  obtain ⟨hβ, -, -⟩ := CoeffRings.coeff_isDedFrac E H l c
  obtain ⟨hβ', -, -⟩ := CoeffRings.coeff_isDedFrac E H l c'
  have := GlobalTheory.IsNormalScheme.of_pred (Z c).normal
  have := GlobalTheory.IsNormalScheme.of_pred (Z c').normal
  have : LocallyOfFiniteType (Z c).s := by
    obtain ⟨N, i, hi, e⟩ := (Z c).proj
    have := isProper_str (𝓞 c.F) N
    rw [← e]; infer_instance
  have := (Z c).jQ_open
  have := (Z c').jQ_open
  have : IsDominant (Z c).jQ := ⟨(Z c).jQ_dense⟩
  have : IsDominant (Z c').jQ := ⟨(Z c').jQ_dense⟩
  have hP : IsPullback rc (pullback.snd _ _) (pullback.snd Xo.s (spMap (algebraMap (KA l) c.F)))
      (spMap (algebraMap c.F c'.F)) :=
    IsPullback.of_right (by rw [hrc₁, hcomp]; exact IsPullback.of_hasPullback _ _) hrc₂ (IsPullback.of_hasPullback _ _)
  have hq : IsPullback q (pullback.snd _ _) (pullback.snd (Z c).s (spMap (algebraMap (𝓞 c.F) c.F)))
      (spMap (algebraMap c.F c'.F)) :=
    isPullback_genericFibre_of_isFinite (algebraMap (𝓞 c.F) c.F) (algebraMap (𝓞 c'.F) c'.F)
      (RingOfIntegers.mapRingHom (algebraMap c.F c'.F)) (algebraMap c.F c'.F) hβ.2.2 hβ'.2.2 rfl (Z c).s (Z c').s
      (pullback.snd Xo.s (spMap (algebraMap (KA l) c.F))) πc hπc (Z c).jQ (Z c).jQ_over (hP.isoPullback.inv ≫ (Z c').jQ)
      (by rw [Category.assoc, (Z c').jQ_over, hP.isoPullback_inv_snd]) q hq₁ hq₂
      (by rw [Category.assoc, hqj, hP.isoPullback_inv_fst_assoc])
  have hnorm := isNormalScheme_genericFibre (algebraMap (𝓞 c'.F) c'.F) hβ'.2.2 (Z c').s
  have hpr : IsProper (pullback.snd (Z c').s (spMap (algebraMap (𝓞 c'.F) c'.F))) := isProper_genStr (Z c')
  have hpr' : IsProper (pullback.snd (Z c).s (spMap (algebraMap (𝓞 c.F) c.F))) := isProper_genStr (Z c)
  have hqp : IsQProjOver (pullback.snd (Z c').s (spMap (algebraMap (𝓞 c'.F) c'.F))) := by
    obtain ⟨N, i, hi, e⟩ := ProjSpace.isProjOver_pullback_snd (algebraMap (𝓞 c'.F) c'.F) (Z c').proj
    exact ⟨N, i, inferInstance, inferInstance, e⟩
  exact exists_descent_of_galois Xo.s (pullback.snd (Z c').s _) (pullback.snd (Z c).s _) hqp (Z c').jQ (Z c').jQ_over
    (Z c).jQ ρ hρ₂ r hr₁ hr₂ hρj q hq rc hrc₁ hrc₂ hqj
end GlobalTheory.GenericDescent
