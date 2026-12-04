-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.hasFDerivAt_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:52:05.042691+00:00
-- url     : https://prove2.me/submissions/bbc8e179-86b7-44b4-b5c8-cbfddcc1615a

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
import Theorems.hex_c9.hex_6f.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_cont_at
import Theorems.hex_8b.hex_6d.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_fd_contOn
import Theorems.hex_c1.hex_4d.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_fderiv_zero_of
import Theorems.hex_23.hex_9b.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_int
import Theorems.hex_b1.hex_85.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_rs_cont
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_65.hex_62.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm_apply
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_8f.hex_c8.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_bound
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution {Φ : X → V1 E} (h : Good Φ) (hℓ : Continuous ℓ) {τ0 : ℂ} (hτ0 : τ0 ≠ 0) :
    HasFDerivAt (fun τ => ∫ v, ℓ v ((Φ v : ℂ → E) τ) ∂μ)
      (∫ v, ((ℓ v).restrictScalars ℝ).comp (fderiv ℝ (Φ v : ℂ → E) τ0) ∂μ) τ0 := by
  have hn : 0 < ‖τ0‖ := norm_pos_iff.2 hτ0
  set r := ‖τ0‖ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hK : IsCompact (Metric.closedBall τ0 r) := isCompact_closedBall _ _
  have hK0 : Metric.closedBall τ0 r ⊆ {τ | τ ≠ 0} := by
    intro τ hτ
    show τ ≠ 0
    rintro rfl
    rw [Metric.mem_closedBall, dist_zero_left] at hτ
    linarith
  have hB : ∀ τ ∈ Metric.ball τ0 r, τ ≠ 0 := fun τ hτ => hK0 (Metric.ball_subset_closedBall hτ)
  obtain ⟨C, hC, hz⟩ := fderiv_zero_of h hK hK0
  obtain ⟨Mf, hMf⟩ := (hC.prod hK).exists_bound_of_continuousOn
    ((fd_contOn h).mono fun q hq => ⟨Set.mem_univ _, hK0 hq.2⟩)
  obtain ⟨Ml, hMl⟩ := hC.exists_bound_of_continuousOn hℓ.continuousOn
  have hc0 : Continuous (fun v => fderiv ℝ (Φ v : ℂ → E) τ0) :=
    (fd_contOn h).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨Set.mem_univ _, hτ0⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
    (F := fun τ v => ℓ v ((Φ v : ℂ → E) τ))
    (F' := fun τ v => ((ℓ v).restrictScalars ℝ).comp (fderiv ℝ (Φ v : ℂ → E) τ))
    (bound := Set.indicator C fun _ => Ml * Mf) (Metric.ball_mem_nhds τ0 hr0) ?_ (good_int μ ℓ h hℓ hτ0) ?_ ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds τ0 hr0] with τ hτ
    exact (hℓ.clm_apply (good_cont_at h (hB τ hτ))).aestronglyMeasurable
  · exact ((rs_cont ℓ hℓ).clm_comp hc0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v τ hτ => ?_
    by_cases hv : v ∈ C
    · rw [Set.indicator_of_mem hv]
      have h1 := hMl v hv
      have h2 := hMf (v, τ) ⟨hv, Metric.ball_subset_closedBall hτ⟩
      calc ‖((ℓ v).restrictScalars ℝ).comp (fderiv ℝ (Φ v : ℂ → E) τ)‖
          ≤ ‖(ℓ v).restrictScalars ℝ‖ * ‖fderiv ℝ (Φ v : ℂ → E) τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖ℓ v‖ * ‖fderiv ℝ (Φ v : ℂ → E) τ‖ := by rw [ContinuousLinearMap.norm_restrictScalars]
        _ ≤ Ml * Mf := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    · rw [Set.indicator_of_notMem hv, hz v hv τ (Metric.ball_subset_closedBall hτ),
        ContinuousLinearMap.comp_zero, norm_zero]
  · exact (continuousOn_const.integrableOn_compact hC).integrable_indicator hC.measurableSet
  · refine Filter.Eventually.of_forall fun v τ hτ => ?_
    exact ((ℓ v).restrictScalars ℝ).hasFDerivAt.comp τ (differentiableAt_of_punctured_smooth (Φ v).2 (hB τ hτ)).hasFDerivAt
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
