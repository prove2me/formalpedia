-- Prove2me | solution 1 for GlobalTheory.GodementSectionReduction.reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:21:56.647654+00:00
-- url     : https://prove2.me/submissions/2f49b037-bc19-47e4-83ce-8543f85db9be

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
import Definitions.hex_4e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionInvariantConvergent
import Theorems.hex_de.hex_cc.Thm_GlobalTheory_GodementSectionReduction_grp_reduce
import Theorems.hex_e9.hex_b6.Thm_GlobalTheory_GodementSectionReduction_wittCoreEmbedding_mem_isotropicStabilizer
import Theorems.hex_df.hex_f8.Thm_GlobalTheory_GodementSectionReduction_exists_decomp
import Theorems.hex_46.hex_e8.Thm_GlobalTheory_GodementSectionReduction_reduce_gl
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_DefiniteQuotient_exists_compact
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_6e.hex_c9.Thm_GlobalTheory_Eis_Conv_Bdd_mul
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_99.hex_71.Thm_GlobalTheory_Eis_Conv_exists_decomp
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_8e.hex_98.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_MixModel_HypDec_continuous_embed
import Theorems.hex_fc.hex_40.Thm_GlobalTheory_MixModel_HypDec_continuous_levi
import Theorems.hex_0e.hex_c8.Thm_GlobalTheory_MixModel_HypDec_levi_mem_GQ
import Theorems.hex_70.hex_4d.Thm_GlobalTheory_MixModel_HypDec_levi_mul_nB
import Theorems.hex_e6.hex_50.Thm_GlobalTheory_MixModel_HypDec_levi_mul_nC
import Theorems.hex_13.hex_0e.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_mem_rationalPoints
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_MixModel_HypDec_wittHyperbolic_anisotropic_commute_levi
import Theorems.hex_b0.hex_f2.Thm_GlobalTheory_MixModel_HypDec_wittHyperbolic_anisotropic_commute_nC
import Theorems.hex_02.hex_b6.Thm_GlobalTheory_MixModel_HypDec_wittHyperbolic_anisotropic_conj_nB
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal TensorProduct
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GodementSectionReduction
open Formalism.UG (bc)
variable {D : D7} {T T₀ : HSp D} {r : ℕ}
variable (d : HypDec T T₀ r)
namespace GlobalTheory.GodementSectionReduction
theorem _root_.solution (h₀ : IsAniso T₀) : ∃ (W : Set (GA D T)) (C : ℝ), IsCompact W ∧ ∀ p : stab d, ∃ γ ∈ stab d ⊓ GQ T,
    ∃ b c, ∃ l : Fin r → ℤ, ∃ w ∈ W, γ * p = d.nB b * d.nC c * d.levi (dg (hf D) l) * w ∧
      (absDet d p : ℝ) ≤ C * ∏ i, (bs D ^ l i)⁻¹ := by
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.Mem.AnisoQuotient.exists_compact D T₀ h₀
  obtain ⟨L, B, hL, hR⟩ := reduce_gl D r
  have hcont : Continuous fun x : GL (Fin r) (AE D) × GA D T₀ => d.levi x.1 * d.emb0 x.2 :=
    (d.continuous_levi.comp continuous_fst).mul (d.continuous_embed.comp continuous_snd)
  refine ⟨_, B, (hL.prod hK).image hcont, fun p => ?_⟩
  obtain ⟨b, s, g, e⟩ := exists_decomp d p
  obtain ⟨g₀, hg₀, κ, hκ, rfl⟩ := hcov g
  obtain ⟨δ, l, c, hc, hred, hle⟩ := hR (onX d p)
  have h1 : d.levi (bc (incA D) δ) ∈ GQ T := d.levi_mem_GQ (rat_mem δ.1) (rat_mem (δ⁻¹).1)
  generalize bc (incA D) δ = u at h1 hred
  exact ⟨d.levi u * d.emb0 g₀⁻¹, mul_mem ⟨levi_mem d _, h1⟩ ⟨wittCoreEmbedding_mem_isotropicStabilizer d _, d.wittDecomp_anisotropicEmbedding_mem_rationalPoints (inv_mem hg₀)⟩,
    u.1 ⬝ (b ⬝ mt T₀ g₀⁻¹⁻¹), skewConj u.1 s, l, d.levi c * d.emb0 κ, ⟨(c, κ), ⟨hc, hκ⟩, rfl⟩,
    grp_reduce e (d.wittHyperbolic_anisotropic_conj_nB _ _) (d.levi_mul_nB _ _) (d.wittHyperbolic_anisotropic_commute_nC _ _) (d.levi_mul_nC _ _)
      ((map_mul d.emb0 _ _).symm.trans (congrArg d.emb0 (inv_mul_cancel_left g₀ κ))) (d.wittHyperbolic_anisotropic_commute_levi _ _)
      ((map_mul d.levi _ _).symm.trans ((congrArg d.levi hred).trans (map_mul d.levi _ _))), hle⟩
end GlobalTheory.GodementSectionReduction
