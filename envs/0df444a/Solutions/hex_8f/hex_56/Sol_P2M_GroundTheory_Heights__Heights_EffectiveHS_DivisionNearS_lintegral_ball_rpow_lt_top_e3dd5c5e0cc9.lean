-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lintegral_ball_rpow_lt_top_e3dd5c5e0cc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:08.333774+00:00
-- url     : https://prove2.me/submissions/5a2311d8-0776-4095-bc2a-7c195ab69d5b

import Mathlib
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Theorems.hex_50.hex_84.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_finrank_real_fin_complex_3fa1bd877bdc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution {D : ℕ} (hD : 1 ≤ D) (w₀ : Fin D → ℂ) (ε a : ℝ)
    (ha : -(2 * D : ℝ) < a) :
    ∫⁻ w in Metric.ball w₀ ε, ENNReal.ofReal (‖w - w₀‖ ^ a) < ⊤ := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hint : IntegrableOn (fun x : Fin D → ℂ => ‖x‖ ^ a) (Metric.ball 0 ε) volume := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ a), finrank_real_fin_complex]
    have hr : -1 < ((2 * D - 1 : ℕ) : ℝ) + a := by
      have : ((2 * D - 1 : ℕ) : ℝ) = 2 * D - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; linarith
    have hII := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε) hr
    rcases le_or_gt ε 0 with hε | hε
    · simp [Ioo_eq_empty (not_lt.mpr hε)]
    · have hon : IntegrableOn (fun y : ℝ => y ^ (((2 * D - 1 : ℕ) : ℝ) + a)) (Ioo 0 ε) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp hII).mono_set Ioo_subset_Ioc_self
      refine (integrableOn_congr_fun (fun y hy => ?_) measurableSet_Ioo).mp hon
      simp only [smul_eq_mul]
      rw [Real.rpow_add hy.1, Real.rpow_natCast]
  have h1 := hint.lintegral_lt_top
  have h2 : ∫⁻ w in Metric.ball w₀ ε, ENNReal.ofReal (‖w - w₀‖ ^ a) =
      ∫⁻ y in Metric.ball (0 : Fin D → ℂ) ε, ENNReal.ofReal (‖y‖ ^ a) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    rw [← lintegral_sub_right_eq_self (fun y => (Metric.ball (0 : Fin D → ℂ) ε).indicator
      (fun y => ENNReal.ofReal (‖y‖ ^ a)) y) w₀]
    congr 1
    funext w
    simp only [indicator, Metric.mem_ball, dist_eq_norm, sub_zero]
  rw [h2]; exact h1
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
