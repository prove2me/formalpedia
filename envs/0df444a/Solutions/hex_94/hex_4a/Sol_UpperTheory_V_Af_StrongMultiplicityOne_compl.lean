-- Prove2me | solution 1 for UpperTheory.V.Af.StrongMultiplicityOne.compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:54:23.92507+00:00
-- url     : https://prove2.me/submissions/b27424bd-aa6b-4a0c-9742-6ce36115d2a5

import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_SmGL_Segment_mem_carrier
import Theorems.hex_6b.hex_01.Thm_GroundTheory_Automorphic_AutomorphicForm_inf_orthRel_eq_bot
import Theorems.hex_b4.hex_6a.Thm_GroundTheory_Automorphic_AutomorphicForm_map_mem_orthRel
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4b.hex_fc.Thm_UpperTheory_V_Fb_mem_carrier
import Theorems.hex_e2.hex_9b.Thm_UpperTheory_V_Fb_stab_central
import Mathlib
import Definitions.hex_01.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_StrongMultOneC
import Definitions.hex_13.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_InnerZero
import Definitions.hex_9c.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Compl
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_f7.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightTranslate
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_c4.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_toOne
import Theorems.hex_7d.hex_9f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_inner_def
import Theorems.hex_75.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_quotTr_one
import Theorems.hex_83.hex_4d.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_a3.hex_e7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_of_mem_cuspForms
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.coe_cuspRep_apply_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.coe_cuspRep_apply_p2mCopy (g : Reduction.normOneGL K n) (v : cuspidalL2 μ) :
    ((cuspRep μ g v : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) =
      RightCosetSpace.rightTranslate Γ₁ μ g (v : Lp ℂ 2 (quotientMeasure Γ₁ μ)) := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_rightTranslate_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_rightTranslate_p2mCopy (g : Reduction.normOneGL K n) (φ ψ : cuspForms K n)
    (hψ : (ψ : AdelicGLn.AdelicGL K n → ℂ) =
      Automorphic.rightTranslate (g : AdelicGLn.AdelicGL K n) (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    cuspToL2 μ ψ = cuspRep μ g (cuspToL2 μ φ) := by
  refine Subtype.ext ?_
  rw [coe_cuspRep_apply_p2mCopy]
  have h1 := (measurePreserving_rightMul μ g).quasiMeasurePreserving.ae_eq (coeFn_cuspToL2 μ φ)
  have h2 : cuspQuot ψ.2.1.isLeftInvariant =
      fun q => cuspQuot φ.2.1.isLeftInvariant (rightMul Γ₁ g q) := by
    funext q
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    rw [rightMul_mk, cuspQuot_mk, cuspQuot_mk, hψ]
    rfl
  refine Lp.ext ((coeFn_cuspToL2 μ ψ).trans ?_)
  rw [h2]
  exact h1.symm.trans (coeFn_rightTranslate Γ₁ μ g _).symm
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.cuspFormLp_rightTranslate_eq_rep_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.cuspFormLp_rightTranslate_eq_rep_p2mCopy {φ ψ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (g : AdelicGLn.AdelicGL K n)
    (hψ : (ψ : AdelicGLn.AdelicGL K n → ℂ) = Automorphic.rightTranslate g (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    cuspToL2 μ ψ = cuspRep μ (toOne g) (cuspToL2 μ φ) :=
  cuspToL2_rightTranslate_p2mCopy μ (toOne g) φ ψ (by
    rw [hψ]
    funext x
    exact (apply_mul_toOne hφ x g).symm)
end GroundTheory.Automorphic.AutomorphicForm
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.petersson_inner_finiteAdelic_invariant_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.petersson_inner_finiteAdelic_invariant_p2mCopy (h : AdelicGLn.FiniteAdelicGL K n) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    inner ℂ (cuspToL2 μ (finRepCusp K n h φ)) (cuspToL2 μ (finRepCusp K n h ψ)) =
      inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) := by
  have e1 := cuspFormLp_rightTranslate_eq_rep_p2mCopy μ hφ (finEmb K n h) (ψ := finRepCusp K n h φ) rfl
  have e2 := cuspFormLp_rightTranslate_eq_rep_p2mCopy μ hψ (finEmb K n h) (ψ := finRepCusp K n h ψ) rfl
  exact (congrArg₂ (inner ℂ) e1 e2).trans (UnitaryRep.inner_map_map (cuspRep μ) _ _ _)
end GroundTheory.Automorphic.AutomorphicForm
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.petersson_inner_eq_integral_quotient_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.petersson_inner_eq_integral_quotient_p2mCopy (φ ψ : cuspForms K n) :
    inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) =
      ∫ q, starRingEnd ℂ (cuspQuot φ.2.1.isLeftInvariant q) * cuspQuot ψ.2.1.isLeftInvariant q
        ∂(quotientMeasure Γ₁ μ) := by
  rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cuspToL2 μ φ, coeFn_cuspToL2 μ ψ] with q h1 h2
  rw [h1, h2, RCLike.inner_apply']
end GroundTheory.Automorphic.AutomorphicForm
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.petersson_inner_lieAlgebra_skewAdjoint_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.petersson_inner_lieAlgebra_skewAdjoint_p2mCopy (X : (isExpLieAlgebra K n).lieSubalgebra) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    inner ℂ (cuspToL2 μ ((gkModuleCusp K n).ρ X φ)) (cuspToL2 μ ψ) +
      inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ((gkModuleCusp K n).ρ X ψ)) = 0 := by
  have := Reduction.isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  have hI : ∀ χ χ' : cuspForms K n, Integrable (fun q => starRingEnd ℂ (cuspQuot χ.2.1.isLeftInvariant q) *
      cuspQuot χ'.2.1.isLeftInvariant q) (quotientMeasure Γ₁ μ) := by
    intro χ χ'
    obtain ⟨C, hC⟩ := exists_norm_le_of_mem_cuspForms χ.2
    obtain ⟨C', hC'⟩ := exists_norm_le_of_mem_cuspForms χ'.2
    refine Integrable.of_bound (((continuous_star.comp (continuous_cuspQuot _ χ.2.1.continuous)).mul
      (continuous_cuspQuot _ χ'.2.1.continuous)).aestronglyMeasurable) (C * C')
      (Eventually.of_forall fun q => ?_)
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    rw [norm_mul, RCLike.norm_conj, cuspQuot_mk, cuspQuot_mk]
    exact mul_le_mul (hC y y.2) (hC' y y.2) (norm_nonneg _) ((norm_nonneg _).trans (hC y y.2))
  have e1 := petersson_inner_eq_integral_quotient_p2mCopy μ ((gkModuleCusp K n).ρ X φ) ψ
  have e2 := petersson_inner_eq_integral_quotient_p2mCopy μ φ ((gkModuleCusp K n).ρ X ψ)
  refine (congrArg₂ (· + ·) e1 e2).trans ?_
  rw [← integral_add (hI _ _) (hI _ _)]
  have h := integral_ρ_add_eq_zero μ X hφ hψ
  simp only [quotTr_one] at h
  exact h
end GroundTheory.Automorphic.AutomorphicForm
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.petersson_inner_maximalCompact_invariant_p2mCopy with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.petersson_inner_maximalCompact_invariant_p2mCopy (k : archCompact K n) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    inner ℂ (cuspToL2 μ ((gkModuleCusp K n).σ k φ)) (cuspToL2 μ ((gkModuleCusp K n).σ k ψ)) =
      inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) := by
  have e1 := cuspFormLp_rightTranslate_eq_rep_p2mCopy μ hφ (infEmb K n k) (ψ := (gkModuleCusp K n).σ k φ) rfl
  have e2 := cuspFormLp_rightTranslate_eq_rep_p2mCopy μ hψ (infEmb K n k) (ψ := (gkModuleCusp K n).σ k ψ) rfl
  exact (congrArg₂ (inner ℂ) e1 e2).trans (UnitaryRep.inner_map_map (cuspRep μ) _ _ _)
end GroundTheory.Automorphic.AutomorphicForm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
private theorem exists_equiv_mod {M : Type} [AddCommGroup M] [Module ℂ M] (U U' D : Submodule ℂ M)
    (h : U ⊓ D = ⊥) (h' : U' ⊓ D = ⊥) (e : U ⊔ D = U' ⊔ D) :
    ∃ T : U ≃ₗ[ℂ] U', ∀ u, (T u).1 - u.1 ∈ D := by
  have inj : ∀ W : Submodule ℂ M, W ⊓ D = ⊥ → Function.Injective (D.mkQ ∘ₗ W.subtype) := fun W hW => by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx' : x.1 ∈ W ⊓ D := ⟨x.2, (Submodule.Quotient.mk_eq_zero D).1 hx⟩
    rw [hW] at hx'
    exact Subtype.ext hx'
  have rg : ∀ W : Submodule ℂ M, LinearMap.range (D.mkQ ∘ₗ W.subtype) = (W ⊔ D).map D.mkQ := fun W => by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  have er : LinearMap.range (D.mkQ ∘ₗ U.subtype) = LinearMap.range (D.mkQ ∘ₗ U'.subtype) := by
    rw [rg, rg, e]
  refine ⟨(LinearEquiv.ofInjective _ (inj U h)).trans
    ((LinearEquiv.ofEq _ _ er).trans (LinearEquiv.ofInjective _ (inj U' h')).symm), fun u => ?_⟩
  refine (Submodule.Quotient.eq D).1 ?_
  exact congrArg Subtype.val ((LinearEquiv.ofInjective _ (inj U' h')).apply_symm_apply
    (LinearEquiv.ofEq _ _ er (LinearEquiv.ofInjective _ (inj U h) u)))
private theorem iso_of_compl {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {n : ℕ} (π π' : CuspSub E n)
    (D : Submodule ℂ (TR.Sm E n)) (hD : TR.IsStable D) (h : π.V ⊓ D = ⊥) (h' : π'.V ⊓ D = ⊥)
    (hle : π'.V ≤ π.V ⊔ D) : π.Iso π' := by
  have hst : TR.IsStable (π.V ⊓ (π'.V ⊔ D)) := by
    rintro o φ ⟨h1, h2⟩
    refine ⟨π.stable o φ h1, ?_⟩
    obtain ⟨x, hx, d, hd, rfl⟩ := Submodule.mem_sup.1 h2
    rw [map_add]
    exact Submodule.add_mem_sup (π'.stable o x hx) (hD o d hd)
  have hge : π.V ≤ π'.V ⊔ D := by
    rcases π.irred _ inf_le_left hst with h0 | h0
    · refine absurd (eq_bot_iff.2 fun x hx => ?_) π'.ne_bot
      obtain ⟨u, hu, d, hd, rfl⟩ := Submodule.mem_sup.1 (hle hx)
      have hu' : u ∈ π.V ⊓ (π'.V ⊔ D) := ⟨hu, by
        have := Submodule.add_mem_sup hx (D.neg_mem hd)
        rwa [add_neg_cancel_right] at this⟩
      rw [h0, Submodule.mem_bot] at hu'
      rw [← h']
      refine ⟨hx, ?_⟩
      rw [hu', zero_add]
      exact hd
    · exact inf_eq_left.1 h0
  obtain ⟨T, hT⟩ := exists_equiv_mod π.V π'.V D h h'
    (le_antisymm (sup_le hge le_sup_right) (sup_le hle le_sup_right))
  refine ⟨T, fun o φ => Subtype.ext (sub_eq_zero.1 ?_)⟩
  rw [← Submodule.mem_bot ℂ, ← h']
  refine ⟨π'.V.sub_mem (T _).2 (π'.op o _).2, ?_⟩
  have h1 := D.sub_mem (hT (π.op o φ)) (hD o _ (hT φ))
  rw [map_sub, TR.CuspSub.op_val, sub_sub_sub_cancel_right] at h1
  exact h1
private theorem stab_orthRel {E : Type} [Field E] [NumberField E] {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : cuspForms E n →ₗ[ℂ] H)
    (hρ : ∀ X, ∀ a ∈ centralCuspForms E n, ∀ c ∈ centralCuspForms E n,
      inner ℂ (ι ((gkModuleCusp E n).ρ X a)) (ι c) + inner ℂ (ι a) (ι ((gkModuleCusp E n).ρ X c)) = 0)
    (hσ : ∀ k, ∀ a ∈ centralCuspForms E n, ∀ c ∈ centralCuspForms E n,
      inner ℂ (ι ((gkModuleCusp E n).σ k a)) (ι ((gkModuleCusp E n).σ k c)) = inner ℂ (ι a) (ι c))
    (hτ : ∀ g, ∀ a ∈ centralCuspForms E n, ∀ c ∈ centralCuspForms E n,
      inner ℂ (ι (finRepCusp E n g a)) (ι (finRepCusp E n g c)) = inner ℂ (ι a) (ι c))
    {U : Submodule ℂ (cuspForms E n)} (hU : U ≤ centralCuspForms E n) (hs : Fb.Stab U) :
    Fb.Stab (orthRel ι (centralCuspForms E n) U) := by
  refine ⟨fun X φ hφ => ?_, fun k φ hφ => ?_, fun g φ hφ => ?_⟩
  · refine map_mem_orthRel (A' := fun y => -(gkModuleCusp E n).ρ X y) (Fb.stab_central.ρ X)
      (fun x hx y hy => ?_) (fun u hu => U.neg_mem (hs.ρ X u hu)) hφ
    rw [map_neg, inner_neg_left, neg_eq_iff_add_eq_zero]
    exact hρ X x (hU hx) y hy
  · refine map_mem_orthRel (A' := (gkModuleCusp E n).σ k⁻¹) (Fb.stab_central.σ k)
      (fun x hx y hy => ?_) (hs.σ k⁻¹) hφ
    rw [← hσ k _ (hU (hs.σ k⁻¹ x hx)) y hy, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  · refine map_mem_orthRel (A' := finRepCusp E n g⁻¹) (Fb.stab_central.τ g)
      (fun x hx y hy => ?_) (hs.τ g⁻¹) hφ
    rw [← hτ g _ (hU (hs.τ g⁻¹ x hx)) y hy, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
private theorem carrier_le_of_not_iso {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {n : ℕ}
    (π π' : CuspSub E n) (hi : ¬ π.Iso π') (C : Submodule ℂ (cuspForms E n)) (hC : Fb.Stab C)
    (hinf : Fb.carrier π ⊓ C = ⊥) (hle : Fb.carrier π' ≤ Fb.carrier π ⊔ C) : Fb.carrier π' ≤ C := by
  have hst : TR.IsStable (π'.V ⊓ C.map (Fb.ofCusp E n)) := fun o x hx =>
    ⟨π'.stable o x hx.1, hC.map o x hx.2⟩
  rcases π'.irred _ inf_le_left hst with h0 | h0
  · refine absurd (iso_of_compl π π' _ hC.map ?_ h0 ?_) hi
    · rw [← Fb.map_carrier, ← Submodule.map_inf _ Fb.ofCusp_injective, hinf, Submodule.map_bot]
    · rw [← Fb.map_carrier, ← Fb.map_carrier, ← Submodule.map_sup]
      exact Submodule.map_mono hle
  · intro φ' hφ'
    obtain ⟨ψ, hψ, e⟩ := inf_eq_left.1 h0 (Fb.mem_carrier.1 hφ')
    obtain rfl := Fb.ofCusp_injective e
    exact hψ
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V.Af.Smo hiding psiR conv Cen SameSat ArchStep LinChange ArchKir PsiInf EmbY FinKir ChartCont ConvCont ConvFub ConvNice SeedConv EigMap KillP SphAll Vanish OrthStep OrthConv EigOfSat Seed SetUp Pair CenSame
open GlobalTheory.CuspRep (Cinf Lie chart infGL pInf sInf toL lmul invSet)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory.V UpperTheory.V.Af.StrongMultiplicityOne
namespace UpperTheory.V.Af.StrongMultiplicityOne
theorem _root_.solution :
    UpperTheory.V.Af.StrongMultiplicityOne.Compl := by
  intro E _ _ n μ _ U l hs
  exact ⟨_, stab_orthRel (CuspidalSpectrum.cuspToL2 μ) (fun X a ha c hc => petersson_inner_lieAlgebra_skewAdjoint_p2mCopy μ X ha hc)
    (fun k a ha c hc => petersson_inner_maximalCompact_invariant_p2mCopy μ k ha hc) (fun g a ha c hc => petersson_inner_finiteAdelic_invariant_p2mCopy μ g ha hc) l hs,
    CuspidalSpectrum.sup_orthRel_centralCuspForms μ _ l hs.ρ hs.τ, fun φ hφ φ' hφ' => hφ'.2 φ hφ⟩
end UpperTheory.V.Af.StrongMultiplicityOne
