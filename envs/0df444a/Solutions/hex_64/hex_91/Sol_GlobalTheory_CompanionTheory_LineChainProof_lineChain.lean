-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.lineChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:45:44.063322+00:00
-- url     : https://prove2.me/submissions/72db57ab-dde1-4841-9516-e79e0454118e

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_nonneg
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont
import Theorems.hex_76.hex_9f.Thm_GlobalTheory_CompanionTheory_LineChainProof_chain
import Theorems.hex_09.hex_4a.Thm_GlobalTheory_CompanionTheory_LineChainProof_integrable_of_lt_top
import Theorems.hex_c5.hex_01.Thm_GlobalTheory_CompanionTheory_LineChainProof_lint_wt
import Theorems.hex_9e.hex_a8.Thm_GlobalTheory_CompanionTheory_LineChainProof_lint_unit
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.LineChain := by
  intro m z R R' hRR hz
  obtain ⟨C, hC, H⟩ := chain m z R (fun k h => hz k (by linarith))
  refine ⟨C, hC, fun F hd hc hfin => ?_⟩
  have hint : ∀ k, IntegrableOn (wt R (F k)) (Ioi 0) := by
    intro k
    refine Integrable.mono' (integrable_of_lt_top (hc k) (hfin k))
      (wt_cont R (hc k)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_of_nonneg (wt_nonneg R _ t)]
    unfold wt
    have : 2 * R * t ≤ 2 * R' * t := by
      have := mem_Ioi.1 ht
      gcongr
    gcongr
  have key := H F hd hc hint
  rw [lint_wt (hint (Fin.last m)), lint_wt (hint 0)]
  have hX : ∀ k, 0 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2 :=
    fun k => integral_nonneg fun t => by positivity
  have hW : 0 ≤ ∫ t in Ioi (0 : ℝ), wt R (F 0) t := integral_nonneg (wt_nonneg R _)
  generalize hI : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), wt R (F 0) t) = I
  have e : ∀ k, ∫⁻ t in Ioc (0 : ℝ) 1, (‖F k t‖ₑ ^ 2 + I) =
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2) + I := by
    intro k
    rw [lintegral_add_right _ measurable_const, lintegral_const, ← lint_unit (hc k)]
    simp
  simp_rw [e]
  calc ENNReal.ofReal (∫ t in Ioi (0 : ℝ), wt R (F (Fin.last m)) t)
      ≤ ENNReal.ofReal (C * ((∑ k, ∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2) +
          ∫ t in Ioi (0 : ℝ), wt R (F 0) t)) := ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal C * ((∑ k, ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2)) + I) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hX k) hW,
          ENNReal.ofReal_sum_of_nonneg fun k _ => hX k, hI]
    _ ≤ ENNReal.ofReal C * ∑ k, (ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2) + I) := by
        rw [Finset.sum_add_distrib]
        gcongr
        exact Finset.single_le_sum (f := fun _ : Fin (m + 1) => I) (fun _ _ => zero_le)
          (Finset.mem_univ 0)
end GlobalTheory.CompanionTheory.LineChainProof
