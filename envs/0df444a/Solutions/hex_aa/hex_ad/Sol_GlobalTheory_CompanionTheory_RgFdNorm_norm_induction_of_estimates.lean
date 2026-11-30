-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFdNorm.norm_induction_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:26:44.955147+00:00
-- url     : https://prove2.me/submissions/23610872-8c9a-404e-a2ce-1fca84b8da38

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Theorems.hex_df.hex_12.Thm_GlobalTheory_CompanionTheory_RgFdNorm_al_pos
import Theorems.hex_b5.hex_ee.Thm_GlobalTheory_CompanionTheory_RgFdNorm_be_nonneg
import Theorems.hex_0d.hex_3c.Thm_GlobalTheory_CompanionTheory_RgFdNorm_one_div_dimVlam_lamT
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_CompanionTheory_RgFdNorm_one_div_dimVlam
import Theorems.hex_f8.hex_60.Thm_GlobalTheory_CompanionTheory_RgFdNorm_isMu_step
import Theorems.hex_7c.hex_d1.Thm_GlobalTheory_CompanionTheory_RgFdNorm_hI_nonneg
import Theorems.hex_a5.hex_91.Thm_GlobalTheory_CompanionTheory_RgFdNorm_hI_step
import Theorems.hex_a5.hex_e2.Thm_GlobalTheory_CompanionTheory_RgFdNorm_lintegral_hs
import Theorems.hex_36.hex_64.Thm_GlobalTheory_CompanionTheory_RgFdNorm_posDef_pP
import Theorems.hex_b1.hex_de.Thm_GlobalTheory_CompanionTheory_RgFdNorm_hI_le_one
import Theorems.hex_1b.hex_a8.Thm_GlobalTheory_CompanionTheory_RgFdNorm_mass_of_normAt
import Theorems.hex_01.hex_91.Thm_GlobalTheory_CompanionTheory_RgFdNorm_gap_of_le
import Theorems.hex_e9.hex_86.Thm_GlobalTheory_CompanionTheory_RgFdNorm_ae_eq_indicator
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_97.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists_of_dom
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_39.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_dvec_antitone
import Theorems.hex_da.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_isHCParam_lamT
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgFdNorm
theorem _root_.solution : MomW → CoefPow → KNull → HsPol → PhiMul → PhiLe → PhiCont → HsInt → GapNorm → NormInd := by
  intro hMom hC hK hP hM hL _ hS hG n ε hp hq lam hlam T μ hμ
  obtain ⟨h0, hg⟩ := hG n ε hp hq
  obtain ⟨TD⟩ := HW.kType_exists_of_dom ε (Dvec n) (fun a => ⟨Dz n a, by simp [Dvec, Dz]⟩)
    (fun a b hab _ => dvec_antitone hab.le)
  have hUm : Measurable fun z : UJ ε × (KG ε × KG ε) => hI TD (Dz n) (pP (toM z.1)) z.2 :=
    (hS n ε _ TD (Dz n)).1
  have hhm : Measurable fun z : UJ ε × (KG ε × KG ε) => ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2) :=
    (hS n ε _ T μ).1.ennreal_ofReal
  have hmom : ∀ t : ℕ, ⌈h0⌉₊ ≤ t →
      ∫⁻ z, ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2) *
          ENNReal.ofReal (hI TD (Dz n) (pP (toM z.1)) z.2 ^ t) ∂(PP ε) =
        ENNReal.ofReal ((∏ p : IP n, be p) / ∏ p : IP n, (al lam p + t * be p)) := by
    intro t ht
    obtain ⟨Tt⟩ := HW.kType_exists ε (lamT lam t) (isHCParam_lamT hlam t)
    rw [← one_div_dimVlam_lamT hlam.1 t,
      ← mass_of_normAt hS (hg _ (isHCParam_lamT hlam t) (gap_of_le hlam.1 ht)) Tt _ (isMu_step hμ t)]
    refine lintegral_congr fun z => ?_
    rw [hI_step hM hC hlam T TD t Tt μ (posDef_pP hP z.1),
      ENNReal.ofReal_mul (hI_nonneg hM T μ (posDef_pP hP z.1) z.2)]
  have key := hMom _ (PP ε) _ _ (IP n) (al lam) be (∏ p : IP n, be p) ⌈h0⌉₊ hhm hUm
    (fun z => ⟨hI_nonneg hM TD _ (posDef_pP hP z.1) z.2, hI_le_one hP hM hL TD z.1 z.2⟩)
    (al_pos hlam.1) be_nonneg (Finset.prod_nonneg fun p _ => be_nonneg p) hmom
  rw [← one_div_dimVlam hlam.1] at key
  have hmass : ∫⁻ z, ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2) ∂(PP ε) =
      ENNReal.ofReal (1 / dimVlam lam) := by
    rw [lintegral_congr_ae (ae_eq_indicator hP hM hK hlam T TD μ),
      lintegral_indicator (measurableSet_lt measurable_const hUm)]
    exact key
  rw [lintegral_hs hS, hmass, ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
end GlobalTheory.CompanionTheory.RgFdNorm
