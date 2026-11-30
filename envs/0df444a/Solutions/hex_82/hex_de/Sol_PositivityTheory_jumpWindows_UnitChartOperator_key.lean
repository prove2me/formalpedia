-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:53.197846+00:00
-- url     : https://prove2.me/submissions/7611bfa0-6c66-4fa5-9765-4b0a375e4c1d

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_88.hex_e5.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mulI_gI
import Theorems.hex_61.hex_ce.Thm_PositivityTheory_jumpWindows_UnitChartOperator_gI_one
import Theorems.hex_78.hex_da.Thm_PositivityTheory_jumpWindows_UnitChartOperator_lmul_apply
import Theorems.hex_4e.hex_45.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rmul_apply
import Theorems.hex_f7.hex_8c.Thm_PositivityTheory_jumpWindows_UnitChartOperator_exists_mulI_bound
import Theorems.hex_11.hex_b6.Thm_PositivityTheory_jumpWindows_UnitChartOperator_exists_inv_bound
import Theorems.hex_5e.hex_7e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_mulI_right
import Theorems.hex_3c.hex_92.Thm_PositivityTheory_jumpWindows_UnitChartOperator_hasFDerivAt_orb_at
import Theorems.hex_0c.hex_1d.Thm_PositivityTheory_jumpWindows_UnitChartOperator_polyBd_opNorm
import Theorems.hex_bc.hex_6b.Thm_PositivityTheory_jumpWindows_UnitChartOperator_integrable_of_rap
import Theorems.hex_29.hex_29.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rap_rho
import Theorems.hex_af.hex_5a.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_orb_eq
import Theorems.hex_16.hex_5a.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_isUnit_gI
import Theorems.hex_e0.hex_36.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_unit_gI
import Theorems.hex_bb.hex_46.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_crd_apply
import Theorems.hex_b4.hex_61.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_apply
import Theorems.hex_55.hex_bb.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_eq
import Theorems.hex_3d.hex_9e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_norm
import Theorems.hex_d0.hex_22.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_rap_weight
import Theorems.hex_ce.hex_15.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_lmul_norm
import Theorems.hex_a0.hex_e7.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_rmul_norm
import Theorems.hex_35.hex_ec.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_gI_u_norm
import Theorems.hex_9c.hex_31.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_polyG_coord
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
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution [CompleteSpace X] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (hρ : PolyBd ρ) {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu : ∀ y, (u y).val = 1 + Matrix.of (L y)) (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y))
    {𝒢 : Submodule ℂ (V → X)} (h𝒢 : RapidFam ρ 𝒢)
    (hmul : ∀ H ∈ 𝒢, ∀ m : V → ℂ, PolyG m → (fun y => m y • H y) ∈ 𝒢) {H : V → X} (hH : H ∈ 𝒢) :
    ∃ Dv : LieI ι a →L[ℝ] X, HasFDerivAt (orb ρ (∫ y, ρ (u y) (H y) ∂μ)) Dv (oneI ι a) ∧
      ∀ Z, ∃ H' ∈ 𝒢, Dv Z = ∫ y, ρ (u y) (H' y) ∂μ := by
  classical
  obtain ⟨hHc, hHr, D, hD𝒢, hD'⟩ := h𝒢 H hH
  have hDy : ∀ y, HasFDerivAt (orb ρ (H y)) (e_Dy D y) (oneI ι a) := fun y => by
    obtain ⟨D', h1, h2⟩ := hD' y
    rwa [← e_Dy_eq D y D' h1]
  have hrap : ∀ W ∈ 𝒢, Rap (fun y => ρ (u y) (W y)) := fun W hW => by
    obtain ⟨hc, hr, D1, -, hD1⟩ := h𝒢 W hW
    exact rap_rho hρ hu hu' ⟨hc, hr⟩ fun y => (hD1 y).elim fun D' h => ⟨D', h.2⟩
  have hint : Integrable (fun y => ρ (u y) (H y)) μ := integrable_of_rap μ (hrap H hH)
  let F : LieI ι a → V → X := fun M y => orb ρ (H y) (mulI M (gI (u y)))
  have hFe : ∀ M y, F M y = unitChartOperator ρ M (ρ (u y) (H y)) := fun M y => by
    show orb ρ (H y) (mulI M (gI (u y))) = _
    rw [orb_mulI_right, e_orb_eq]
  have hformula : orb ρ (∫ y, ρ (u y) (H y) ∂μ) = fun M => ∫ y, F M y ∂μ := by
    funext M; simp only [hFe, e_orb_eq]; exact ((unitChartOperator ρ M).integral_comp_comm hint).symm
  let F' : LieI ι a → V → (LieI ι a →L[ℝ] X) := fun M y =>
    if h : IsUnit (Matrix.of M) then
      (((ρ (h.unit * u y)).restrictScalars ℝ).comp ((e_Dy D y).comp (lmul (gI (h.unit * u y)⁻¹)))).comp
        (rmul (gI (u y)))
    else 0
  have hF'g : ∀ g y, F' (gI g) y = (((ρ (g * u y)).restrictScalars ℝ).comp
      ((e_Dy D y).comp (lmul (gI (g * u y)⁻¹)))).comp (rmul (gI (u y))) := by
    intro g y
    simp only [F', dif_pos (e_isUnit_gI g), e_unit_gI g]
  have hdiff : ∀ g y, HasFDerivAt (F · y) (F' (gI g) y) (gI g) := by
    intro g y
    rw [hF'g]
    have h1 := hasFDerivAt_orb_at ρ (hDy y) (g * u y)
    have e : gI (g * u y) = rmul (gI (u y)) (gI g) := (mulI_gI g (u y)).symm
    rw [e] at h1
    exact h1.comp (gI g) (rmul (gI (u y))).hasFDerivAt
  obtain ⟨K, hK0, hK⟩ := exists_mulI_bound (ι := ι) (a := a)
  obtain ⟨ε, hε, B0, hB⟩ := exists_inv_bound (ι := ι) (a := a)
  obtain ⟨C, N, hC0, hC⟩ := polyBd_opNorm ρ hρ
  obtain ⟨B, hB0, hBB⟩ : ∃ B : ℝ, 0 ≤ B ∧ B0 ≤ B := ⟨max B0 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, hc0, hcu⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ y, ‖gI (u y)‖ ≤ c * (1 + ‖y‖) ∧ ‖gI (u y)⁻¹‖ ≤ c * (1 + ‖y‖) :=
    ⟨_, by positivity, e_gI_u_norm hu hu'⟩
  obtain ⟨A, hA0, hAM⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ M ∈ Metric.ball (oneI ι a) ε, ‖M‖ ≤ A := by
    refine ⟨‖oneI ι a‖ + ε, by positivity, fun M hM => ?_⟩
    have h1 := mem_ball_iff_norm.1 hM
    have h2 := norm_sub_norm_le M (oneI ι a)
    linarith
  let bound : V → ℝ := fun y => (C * (1 + K * A * c + K * c * B) ^ N * (K * (K * c * B)) * (K * c)) *
    ∑ i, ‖e_crd (ι := ι) (a := a) i‖ * ((1 + ‖y‖) ^ (N + 2) * ‖D (e_b ι a i) y‖)
  have hbound : ∀ y, ∀ M ∈ Metric.ball (oneI ι a) ε, ‖F' M y‖ ≤ bound y := by
    intro y M hM
    have hgA := hAM M hM
    obtain ⟨g, rfl, hg⟩ := hB M hM
    have hgB : ‖gI g⁻¹‖ ≤ B := hg.trans hBB
    obtain ⟨hu1, hu2⟩ := hcu y
    have ht1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have n1 : ‖gI (g * u y)‖ ≤ K * A * (c * (1 + ‖y‖)) := by
      rw [← mulI_gI]; refine (hK _ _).trans ?_; gcongr
    have n2 : ‖gI (g * u y)⁻¹‖ ≤ K * (c * (1 + ‖y‖)) * B := by
      rw [_root_.mul_inv_rev, ← mulI_gI]; refine (hK _ _).trans ?_; gcongr
    have nρ : ‖ρ (g * u y)‖ ≤ C * ((1 + K * A * c + K * c * B) * (1 + ‖y‖)) ^ N := by
      refine (hC _).trans ?_
      gcongr
      calc 1 + ‖gI (g * u y)‖ + ‖gI (g * u y)⁻¹‖
          ≤ (1 + ‖y‖) + K * A * (c * (1 + ‖y‖)) + K * (c * (1 + ‖y‖)) * B := by linarith
        _ = (1 + K * A * c + K * c * B) * (1 + ‖y‖) := by ring
    have nl : ‖lmul (gI (g * u y)⁻¹)‖ ≤ K * (K * (c * (1 + ‖y‖)) * B) :=
      (e_lmul_norm hK0 hK _).trans (by gcongr)
    have nr : ‖rmul (gI (u y))‖ ≤ K * (c * (1 + ‖y‖)) := (e_rmul_norm hK0 hK _).trans (by gcongr)
    have nD := e_Dy_norm D y
    have hS : ∑ i, ‖e_crd (ι := ι) (a := a) i‖ * ((1 + ‖y‖) ^ (N + 2) * ‖D (e_b ι a i) y‖) =
        (1 + ‖y‖) ^ (N + 2) * ∑ i, ‖e_crd (ι := ι) (a := a) i‖ * ‖D (e_b ι a i) y‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hF'g]
    calc _ ≤ ‖ρ (g * u y)‖ * (‖e_Dy D y‖ * ‖lmul (gI (g * u y)⁻¹)‖) * ‖rmul (gI (u y))‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [ContinuousLinearMap.norm_restrictScalars]
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * ((1 + K * A * c + K * c * B) * (1 + ‖y‖)) ^ N) *
            ((∑ i, ‖e_crd (ι := ι) (a := a) i‖ * ‖D (e_b ι a i) y‖) * (K * (K * (c * (1 + ‖y‖)) * B))) *
            (K * (c * (1 + ‖y‖))) := by
          gcongr
      _ = bound y := by
          simp only [bound]; rw [hS, mul_pow]; ring
  have hbi : Integrable bound μ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _) _
    obtain ⟨hc, hr, -⟩ := h𝒢 _ (hD𝒢 (e_b ι a i))
    exact integrable_of_rap μ (e_rap_weight ⟨hc, hr⟩ (N + 2))
  let H' : LieI ι a → V → X := fun Z y =>
    ∑ i, (((e_b ι a).coord i (mulI (gI (u y)⁻¹) (mulI Z (gI (u y)))) : ℝ) : ℂ) • D (e_b ι a i) y
  have hH' : ∀ Z, H' Z ∈ 𝒢 := fun Z => by
    have : H' Z = ∑ i, (fun y => (((e_b ι a).coord i (mulI (gI (u y)⁻¹) (mulI Z (gI (u y)))) : ℝ) : ℂ) •
        D (e_b ι a i) y) := by
      funext y; simp [H', Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => hmul _ (hD𝒢 _) _ (e_polyG_coord hu hu' Z i)
  have hF'Z : ∀ y Z, F' (oneI ι a) y Z = ρ (u y) (H' Z y) := by
    intro y Z
    rw [← gI_one, hF'g]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', lmul_apply,
      rmul_apply, one_mul, e_Dy_apply, H']
  have hF'c : Continuous (F' (oneI ι a)) := by
    refine continuous_clm_apply.2 fun Z => ?_
    simp_rw [hF'Z]
    exact (hrap _ (hH' Z)).1
  have hFc : ∀ M, Continuous (F M) := fun M => by
    have : F M = fun y => unitChartOperator ρ M (ρ (u y) (H y)) := funext (hFe M)
    rw [this]; exact (unitChartOperator ρ M).continuous.comp (hrap H hH).1
  have hF1 : Integrable (F (oneI ι a)) μ := by
    have : F (oneI ι a) = fun y => unitChartOperator ρ (oneI ι a) (ρ (u y) (H y)) := funext (hFe _)
    rw [this]; exact (unitChartOperator ρ _).integrable_comp hint
  have hmem : oneI ι a ∈ Metric.ball (oneI ι a) ε := Metric.mem_ball_self hε
  have hF'int : Integrable (F' (oneI ι a)) μ :=
    Integrable.mono' hbi hF'c.aestronglyMeasurable (Filter.Eventually.of_forall fun y => hbound y _ hmem)
  have hdiffb : ∀ y, ∀ M ∈ Metric.ball (oneI ι a) ε, HasFDerivAt (F · y) (F' M y) M := by
    intro y M hM; obtain ⟨g, rfl, -⟩ := hB M hM; exact hdiff g y
  refine ⟨∫ y, F' (oneI ι a) y ∂μ, ?_, fun Z => ⟨H' Z, hH' Z, ?_⟩⟩
  · rw [hformula]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hε)
      (Filter.Eventually.of_forall fun M => (hFc M).aestronglyMeasurable) hF1 hF'c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hbound y) hbi (Filter.Eventually.of_forall fun y => hdiffb y)
  · rw [ContinuousLinearMap.integral_apply hF'int]
    simp only [hF'Z]
end PositivityTheory.jumpWindows.UnitChartOperator
