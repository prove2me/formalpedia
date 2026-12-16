-- Prove2me | solution 1 for GlobalTheory.LieDual.exists_tangent_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:28:31.363479+00:00
-- url     : https://prove2.me/submissions/85e5473d-4d37-48d7-9a62-262b9adc9951

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_ea.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjectiveStatement
import Definitions.hex_c6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomologyStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZeroStatement
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpFormEqZeroOfTangent
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorFunctionalGlobalFormsAbelianS
import Theorems.hex_8c.hex_e2.Thm_GlobalTheory_LieDual_tanVal_pullForm
import Theorems.hex_ab.hex_fe.Thm_GlobalTheory_LieDual_isPullForm_glob
import Theorems.hex_9f.hex_5a.Thm_GlobalTheory_LieDual_lieVal_apply
import Theorems.hex_e4.hex_ef.Thm_GlobalTheory_LieDual_exists_tangent_field
import Theorems.hex_3a.hex_68.Thm_GlobalTheory_LieDual_exists_lieBasis_lift
import Theorems.hex_d0.hex_d9.Thm_GlobalTheory_LieDual_exists_lift_of_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_Cris_IsMor_of_dividedPowersZeroIdeal
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_17.hex_33.Thm_GlobalTheory_LieInjField_lieVal_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_Serre_Lie_hom_smul_left
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_ShFam_FinalTheorems_glob
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_T_affinePairRestriction_injective_firstCohomology
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieDual
variable {R R' : Type} [CommRing R] [CommRing R']
set_option maxHeartbeats 1600000
namespace GlobalTheory.LieDual
theorem _root_.solution (hC : GlobalTheory.Published.CrystallineSmoothLift)
    (hH : GlobalTheory.Published.AbelianHodgeDeRham) (K : Type) [Field K] [Algebra R K]
    (hσ : Function.Surjective (algebraMap R K)) (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (g : ℕ)
    (hab : IsAbelianScheme A) (hdim : SmoothOfRelativeDimension g A.hom)
    (ψ : Module.Dual R (GlobForm (A.hom ≫ 𝟙 (Sp R)))) :
    ∃ v : Serre.Lie (Serre.intAct A), ∀ f,
      algebraMap R K (tanVal v.hom f) = algebraMap R K (ψ (glob _ f)) := by
  obtain ⟨B, _, _, φ, hφ, y, hy, hl⟩ := exists_lieBasis_lift (algebraMap R K) A g hdim
  have hab' : IsAbelianScheme B := GlobalTheory.PolPull.isAbelianScheme_of_isGrpPullback hab hφ
  have hdim' : SmoothOfRelativeDimension g B.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback hφ.1 hdim
  have m : IsMor (dp0 R) (A.hom ≫ 𝟙 (Sp R)) (dp0 K) (B.hom ≫ 𝟙 (Sp K)) (algebraMap R K) φ :=
    IsMor.of_dividedPowersZeroIdeal _ hφ.1.w
  obtain ⟨e, he⟩ : ∃ e : K ⊗[R] GlobForm (A.hom ≫ 𝟙 (Sp R)) ≃ₗ[K] GlobForm (B.hom ≫ 𝟙 (Sp K)),
      ∀ c, IsPullForm m.w c (e (1 ⊗ₜ c)) :=
    ((hH R A g hab hdim).2.2.2.2.2 K B.left B.hom φ hφ.1).2.1
  have hp : ∀ f, glob _ (m.pullForm f) = e (1 ⊗ₜ glob _ f) := fun f ↦
    (GlobalTheory.T.affinePairRestriction_injective_firstCohomology φ (B.hom ≫ 𝟙 (Sp K))).2.1 ((isPullForm_glob m f).symm.trans (he _))
  obtain ⟨v', hv'⟩ := exists_tangent_field hC hH B g hab' hdim' hy
    (Module.Dual.baseChange K ψ ∘ₗ e.symm.toLinearMap)
  have hb : ∀ i, ∃ u : K, u ≠ 0 ∧ ∃ v, ∀ f,
      lieVal B (u • Serre.Lie.basis (Serre.intAct B) hy i) (m.pullForm f) =
        algebraMap R K (lieVal A v f) := fun i ↦
    (hl i).elim fun u h ↦ h.elim fun w h ↦ ⟨u, h.1, Serre.Lie.mk _ w h.2.1, fun f ↦ by
      have k : (u • Serre.Lie.basis (Serre.intAct B) hy i).hom.left ≫ φ =
          spMap (Chart.dualMapR (algebraMap R K)) ≫ w.left := by
        rw [Serre.Lie.hom_smul_left, Serre.Lie.hom_basis]
        exact h.2.2
      rw [lieVal_apply, lieVal_apply, Serre.Lie.hom_mk]
      exact tanVal_pullForm m k f⟩
  obtain ⟨v, hv⟩ := exists_lift_of_basis hσ (lieVal A) (lieVal B) m.pullForm
    (Serre.Lie.basis (Serre.intAct B) hy) hb v'
  refine ⟨v, fun f ↦ (hv f).symm.trans ((hv' _).trans ?_)⟩
  rw [hp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]
end GlobalTheory.LieDual
