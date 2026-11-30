-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RegFixedBallMass_proof_d138987de192
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T05:07:54.411797+00:00
-- url     : https://prove2.me/submissions/5358cae3-11a4-4038-9098-8fb869ecd518

import Mathlib
import Definitions.hex_0f.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFixedBallMass
import Definitions.hex_d6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegDensNonneg
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_CutOffNear
import Definitions.hex_83.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegBallMass
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_0a.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFixedBallMass
import Theorems.hex_25.hex_75.Thm_P2M_GroundTheory_Heights__Heights_RegFixedBallMass_chartDens_weight_mono_807676a64ee3
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_9a.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionCluster_proof_477bb4961448
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_a5.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModelProper_proof_63b250feae60
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_3d.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_ae_eval_ne_zero_9e323230ff5d
import Theorems.hex_43.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_exists_poly_of_linEval_eq_zero_1a20ed7e007c
import Theorems.hex_89.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_norm_chartDens_le_7e34c9bb0f45
import Theorems.hex_1f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_proof_dfe9c2a6cf8c
import Theorems.hex_2c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LogInt_ae_eval_ne_zero_e1e014cbbf7d
import Theorems.hex_0c.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_RegBallMass_chartDens_indicator_mono_6ce5d838cf83
import Theorems.hex_ea.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_RegBallMass_measurable_chartDens_indicator_29eab0d92680
import Theorems.hex_e8.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RegBallMass_proof_fdc7e2a04306
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_abs_chartDens_le_2f3f1c71cee6
import Theorems.hex_72.hex_49.Thm_P2M_GroundTheory_Heights__Heights_contDiff_euclPot_53e03a97724f
import Theorems.hex_05.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_contDiff_logReg_5c8a3bcec6de
import Theorems.hex_9d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_exists_cutoff_near_59bbf0c7e3b1
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open RegFixedBallMass
namespace GroundTheory.Heights₂.Heights
namespace RegFixedBallMass
theorem _root_.solution (hN : RegDensNonneg.Statement) (hS : StokesOnChart.Statement)
    (hL : LogIntegrable.Statement) (hC : ChartMassCompact.Statement) : RegFixedBallMass.Statement := by
  intro n d J A u R hJ hdim hA hu
  obtain ⟨θ, hθs, hθ01, hθU, V, -, hBV, hθV⟩ :=
    exists_cutoff_near (S := Metric.closedBall (0 : Fin n → ℂ) R) Metric.isClosed_closedBall
      Metric.isOpen_ball (Metric.closedBall_subset_ball (lt_add_one R))
  have hθR : tsupport θ ⊆ Metric.closedBall 0 (R + 1) := hθU.trans Metric.ball_subset_closedBall
  have hθc : HasCompactSupport θ :=
    (isCompact_closedBall (0 : Fin n → ℂ) (R + 1)).of_isClosed_subset (isClosed_tsupport θ) hθR
  have hθw : ∀ x, (Metric.closedBall (0 : Fin n → ℂ) R).indicator (fun _ => (1 : ℝ)) x ≤ θ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℂ) R
    · rw [Set.indicator_of_mem hx, hθV x (hBV hx)]
    · rw [Set.indicator_of_notMem hx]
      exact (hθ01 x).1
  have hηs : ∀ i : Fin d, SmoothNear (zeroSet J) ((fun _ => euclPot) i) :=
    fun _ => smoothNear_of_contDiff (contDiff_euclPot n)
  have hθη : ∀ i : Fin (d + 1), SmoothNear (zeroSet J) (vecCons θ (fun _ => euclPot) i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using smoothNear_of_contDiff (S := zeroSet J) hθs
    · simpa using hηs i
  have hu2 : linForm ((2 : ℂ) • u) ∉ J := by
    have he : linForm ((2 : ℂ) • u) = C 2 * linForm u := by
      simp [linForm, Finset.mul_sum, ← mul_assoc, C_mul]
    intro hm
    apply hu
    have := J.mul_mem_left (C (1 / 2 : ℂ)) (he ▸ hm)
    rwa [← mul_assoc, ← C_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, C_1, one_mul] at this
  obtain ⟨P, hP, hPy⟩ := LelongRegularise.exists_poly_of_linEval_eq_zero hJ hA hu
  have hgood : ∀ᵐ y : Fin (d + 1) → ℂ, ∀ x ∈ fibre J A y, linEval u x ≠ 0 := by
    filter_upwards [LelongRegularise.ae_eval_ne_zero P hP] with y hy x hx h0
    exact hy (hPy y x hx h0)
  have hTi := (hL n (d + 1) J A u _ (R + 1) hJ hdim hA hu hθη).add
    (hL n (d + 1) J A ((2 : ℂ) • u) _ (R + 1) hJ hdim hA hu2 hθη)
  refine ⟨∫ y, (chartAbsDens J A ((Metric.closedBall 0 (R + 1)).indicator fun x => Real.log ‖linEval u x‖)
      (vecCons θ fun _ => euclPot) + chartAbsDens J A ((Metric.closedBall 0 (R + 1)).indicator
        fun x => Real.log ‖linEval ((2 : ℂ) • u) x‖) (vecCons θ fun _ => euclPot)) y, fun ε hε => ?_⟩
  have hgs : ∀ i : Fin (d + 1), SmoothNear (zeroSet J) (vecCons (logReg u ε) (fun _ => euclPot) i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using smoothNear_of_contDiff (S := zeroSet J) (contDiff_logReg u hε.1)
    · simpa using hηs i
  have hGi : Integrable (chartDens J A θ (vecCons (logReg u ε) fun _ => euclPot)) :=
    (hC n (d + 1) J A θ _ hJ hdim hA hθs.continuous.continuousOn hgs (Or.inl hθc)).mono'
      (SheetSumMeasurable.proof n (d + 1) J A θ _ hJ hdim hA hθs.continuous.measurable
        hgs).1.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using abs_chartDens_le J A θ _ y)
  have hFi : Integrable (chartDens J A ((Metric.closedBall 0 R).indicator fun _ => 1)
      (vecCons (logReg u ε) fun _ => euclPot)) :=
    hGi.mono' (RegBallMass.measurable_chartDens_indicator hJ hdim hA u hε.1
        Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h0 := (RegBallMass.chartDens_indicator_mono hN hA u hε.1
          (subset_refl (Metric.closedBall (0 : Fin n → ℂ) R)) y).1
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact chartDens_weight_mono hN hA u hε.1 hθw y)
  refine ⟨hFi, ?_⟩
  calc ∫ y, chartDens J A ((Metric.closedBall 0 R).indicator fun _ => 1)
        (vecCons (logReg u ε) fun _ => euclPot) y
      ≤ ∫ y, chartDens J A θ (vecCons (logReg u ε) fun _ => euclPot) y :=
        integral_mono hFi hGi fun y => chartDens_weight_mono hN hA u hε.1 hθw y
    _ = ∫ y, chartDens J A (logReg u ε) (vecCons θ fun _ => euclPot) y :=
        hS n d J A θ (logReg u ε) (fun _ => euclPot) hJ hdim hA (smoothNear_of_contDiff hθs)
          (smoothNear_of_contDiff (contDiff_logReg u hε.1)) hηs (Or.inl hθc)
    _ ≤ ‖∫ y, chartDens J A (logReg u ε) (vecCons θ fun _ => euclPot) y‖ := Real.le_norm_self _
    _ ≤ _ := norm_integral_le_of_norm_le hTi (by
        filter_upwards [hgood] with y hy
        exact LelongRegularise.norm_chartDens_le hA _ hθR hε.1 hε.2 hy)
end RegFixedBallMass
end GroundTheory.Heights₂.Heights
