-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.rapidFam_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:19.366161+00:00
-- url     : https://prove2.me/submissions/14e07d81-0b29-4b6d-9cc1-4048c76b2caf

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_78.hex_da.Thm_PositivityTheory_jumpWindows_UnitChartOperator_lmul_apply
import Theorems.hex_4e.hex_45.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rmul_apply
import Theorems.hex_75.hex_a9.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_zero
import Theorems.hex_06.hex_5d.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_add
import Theorems.hex_b6.hex_d7.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


attribute [local simp] PositivityTheory.jumpWindows.UnitChartOperator.lmul_apply
attribute [local simp] PositivityTheory.jumpWindows.UnitChartOperator.rmul_apply

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)}
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution {𝒢 : Submodule ℂ (V → X)} (h𝒢 : RapidFam ρ 𝒢) : RapidFam ρ (Mult 𝒢) := by
  intro H hH
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, hG, m, ⟨hmc, C, k, hC⟩, rfl⟩ := hx
    obtain ⟨hGc, hGr, D, hD𝒢, hD⟩ := h𝒢 G hG
    refine ⟨hmc.smul hGc, fun N => ?_, fun Z y => m y • D Z y, fun Z => ?_, fun y => ?_⟩
    · obtain ⟨C', hC'⟩ := hGr (N + k)
      refine ⟨max C 0 * C', fun y => ?_⟩
      have hmy : ‖m y‖ ≤ max C 0 * (1 + ‖y‖) ^ k :=
        (hC y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [norm_smul]
      calc (1 + ‖y‖) ^ N * (‖m y‖ * ‖G y‖)
          ≤ (1 + ‖y‖) ^ N * ((max C 0 * (1 + ‖y‖) ^ k) * ‖G y‖) := by gcongr
        _ = max C 0 * ((1 + ‖y‖) ^ (N + k) * ‖G y‖) := by rw [pow_add]; ring
        _ ≤ max C 0 * C' := mul_le_mul_of_nonneg_left (hC' y) (le_max_right _ _)
    · exact Submodule.subset_span ⟨D Z, hD𝒢 Z, m, ⟨hmc, C, k, hC⟩, rfl⟩
    · obtain ⟨D', hD'1, hD'2⟩ := hD y
      refine ⟨m y • D', fun Z => by simp [hD'1], ?_⟩
      show HasFDerivAt (orb ρ (m y • G y)) _ _
      rw [orb_smul]
      exact hD'2.const_smul (m y)
  | zero =>
    refine ⟨continuous_zero, fun N => ⟨0, fun y => by simp⟩, fun _ => 0, fun _ => Submodule.zero_mem _,
      fun y => ⟨0, fun Z => by simp, ?_⟩⟩
    show HasFDerivAt (orb ρ 0) _ _
    rw [orb_zero]
    exact hasFDerivAt_const _ _
  | add x z _ _ hx hz =>
    obtain ⟨hxc, hxr, Dx, hDx, hx'⟩ := hx
    obtain ⟨hzc, hzr, Dz, hDz, hz'⟩ := hz
    refine ⟨hxc.add hzc, fun N => ?_, fun Z => Dx Z + Dz Z, fun Z => Submodule.add_mem _ (hDx Z) (hDz Z),
      fun y => ?_⟩
    · obtain ⟨C1, h1⟩ := hxr N
      obtain ⟨C2, h2⟩ := hzr N
      refine ⟨C1 + C2, fun y => ?_⟩
      have e1 := h1 y
      have e2 := h2 y
      calc (1 + ‖y‖) ^ N * ‖(x + z) y‖ ≤ (1 + ‖y‖) ^ N * (‖x y‖ + ‖z y‖) := by
            gcongr; exact norm_add_le (x y) (z y)
        _ ≤ C1 + C2 := by rw [mul_add]; linarith
    · obtain ⟨D1, e1, h1⟩ := hx' y
      obtain ⟨D2, e2, h2⟩ := hz' y
      refine ⟨D1 + D2, fun Z => by simp [e1, e2], ?_⟩
      show HasFDerivAt (orb ρ (x y + z y)) _ _
      rw [orb_add]
      exact h1.add h2
  | smul c x _ hx =>
    obtain ⟨hxc, hxr, Dx, hDx, hx'⟩ := hx
    refine ⟨hxc.const_smul c, fun N => ?_, fun Z => c • Dx Z, fun Z => Submodule.smul_mem _ c (hDx Z),
      fun y => ?_⟩
    · obtain ⟨C1, h1⟩ := hxr N
      refine ⟨‖c‖ * C1, fun y => ?_⟩
      calc (1 + ‖y‖) ^ N * ‖(c • x) y‖ = ‖c‖ * ((1 + ‖y‖) ^ N * ‖x y‖) := by
            rw [Pi.smul_apply, norm_smul]; ring
        _ ≤ ‖c‖ * C1 := mul_le_mul_of_nonneg_left (h1 y) (norm_nonneg _)
    · obtain ⟨D1, e1, h1⟩ := hx' y
      refine ⟨c • D1, fun Z => by simp [e1], ?_⟩
      show HasFDerivAt (orb ρ (c • x y)) _ _
      rw [orb_smul]
      exact h1.const_smul c
end PositivityTheory.jumpWindows.UnitChartOperator
