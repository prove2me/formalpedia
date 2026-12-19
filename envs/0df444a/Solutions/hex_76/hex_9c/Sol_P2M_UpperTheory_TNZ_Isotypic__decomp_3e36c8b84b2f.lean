-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__decomp_3e36c8b84b2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:45:44.655418+00:00
-- url     : https://prove2.me/submissions/3e0d60d4-58b0-497f-972f-b08c6cfb5387

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_90.hex_5b.Thm_P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe
import Theorems.hex_39.hex_8c.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448
import Theorems.hex_05.hex_e8.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74
import Theorems.hex_f3.hex_22.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
import Theorems.hex_31.hex_50.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_ne_of_mem_ed8d20d16430
import Theorems.hex_77.hex_97.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e
import Theorems.hex_8e.hex_4b.Thm_P2M_UpperTheory_TNZ_Isotypic__finrank_eigSub_6446f95a5439
import Theorems.hex_23.hex_1d.Thm_P2M_UpperTheory_TNZ_Isotypic__trace_proj_7b0af9e4e42e
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_26.hex_0e.Thm_Formalism_HermitianLattices_Ext_L3_U0_proj_mem
import Theorems.hex_9f.hex_73.Thm_Formalism_IndefR_Cx_proj_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_0d.hex_3a.Thm_Formalism_L2_SG_Pf_MeasInfW_hPP
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_13.hex_68.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtNormSquare_trace_proj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_ZH_GradedCharts_proj_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_b7.hex_40.Thm_P2M_PI_SerBridgeGLW_card_ne_zero__dc2cceebfad7
import Theorems.hex_96.hex_45.Thm_PI_ScRefExists_WF_proj_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] (R : Γ →* Module.End ℂ V)
    (χ : ι → Γ →* ℂˣ) (d : ι → ℕ) (hχ : Function.Injective χ)
    (htr : ∀ g, LinearMap.trace ℂ V (R g) = ∑ b, (d b : ℂ) * (χ b g : ℂ))
    (hdim : ∑ b, d b = finrank ℂ V) :
    (∀ b, finrank ℂ (eigSub R (χ b)) = d b) ∧ ∀ v, v = ∑ b, proj R (χ b) v := by
  have htp : ∀ b, LinearMap.trace ℂ V (proj R (χ b)) = d b := by
    intro b
    rw [trace_proj]
    have h1 : ∑ g, (((χ b g)⁻¹ : ℂˣ) : ℂ) * LinearMap.trace ℂ V (R g) =
        ∑ c, (d c : ℂ) * ∑ g, (((χ b g)⁻¹ : ℂˣ) : ℂ) * (χ c g : ℂ) := by
      simp_rw [htr, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by ring
    rw [h1, Finset.sum_eq_single b, orth_self]
    · rw [mul_comm, mul_assoc, mul_inv_cancel₀ card_ne_zero', mul_one]
    · intro c _ hcb
      rw [orth_ne (fun h => hcb (hχ h).symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  have hfin : ∀ b, finrank ℂ (eigSub R (χ b)) = d b := fun b => by
    exact_mod_cast (finrank_eigSub R (χ b)).trans (htp b)
  refine ⟨hfin, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : Module.End ℂ V, E = ∑ b, proj R (χ b) := ⟨_, rfl⟩
  have hEv : ∀ v, E v = ∑ b, proj R (χ b) v := fun v => by
    rw [hE, LinearMap.sum_apply]
  have hPP : ∀ b v, proj R (χ b) (E v) = proj R (χ b) v := by
    intro b v
    rw [hEv, map_sum, Finset.sum_eq_single b]
    · exact proj_self_of_mem R _ (proj_mem R _ _)
    · intro c _ hcb
      exact proj_ne_of_mem R (fun h => hcb (hχ h).symm) (proj_mem R _ _)
    · intro h
      exact absurd (Finset.mem_univ b) h
  have hEE : ∀ v, E (E v) = E v := fun v => by
    rw [hEv (E v)]
    simp_rw [hPP]
    exact (hEv v).symm
  have hproj : LinearMap.IsProj (LinearMap.range E) E :=
    ⟨fun v => LinearMap.mem_range_self E v, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact hEE u⟩
  have htrE : LinearMap.trace ℂ V E = finrank ℂ V := by
    rw [hE, map_sum]
    simp_rw [htp]
    rw [← Nat.cast_sum, hdim]
  have hr : finrank ℂ (LinearMap.range E) = finrank ℂ V := by
    exact_mod_cast hproj.trace.symm.trans htrE
  have htop := Submodule.eq_top_of_finrank_eq hr
  intro v
  have hv : v ∈ LinearMap.range E := htop ▸ Submodule.mem_top
  obtain ⟨u, rfl⟩ := hv
  rw [← hEv (E u), hEE]
end UpperTheory.TNZ.Isotypic₂
