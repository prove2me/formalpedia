-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.diffOn_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:23.155212+00:00
-- url     : https://prove2.me/submissions/efc19a2b-4913-41cd-8635-44ffac16dae3

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
import Theorems.hex_ed.hex_3a.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_circle_swap
import Theorems.hex_98.hex_df.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_contOn_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution (ν : Measure X) [IsFiniteMeasure ν] (F : ℂ → X → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (U ×ˢ Set.univ)) (hd : ∀ x, DifferentiableOn ℂ (F · x) U)
    (hb : ∀ S ⊆ U, IsCompact S → ∃ M, ∀ z ∈ S, ∀ x, ‖F z x‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂ν) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let R : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hR : (0 : ℝ) < R := by show 0 < r / 2; positivity
  have hsub : closedBall z₀ R ⊆ U := (closedBall_subset_ball (show (R : ℝ) < r by show r / 2 < r; linarith)).trans hrU
  obtain ⟨M, hM⟩ := hb _ hsub (isCompact_closedBall z₀ R)
  have hsph : sphere z₀ (R : ℝ) ⊆ closedBall z₀ R := sphere_subset_closedBall
  have hcont : ContinuousOn (fun z => ∫ x, F z x ∂ν) (sphere z₀ R) :=
    contOn_integral ν F (hc.mono (Set.prod_mono (hsph.trans hsub) le_rfl)) fun z hz => hM z (hsph hz)
  have hps := hasFPowerSeriesOn_cauchy_integral (hcont.circleIntegrable hR.le) (by exact_mod_cast hR)
  have key : ∀ w ∈ ball z₀ (R : ℝ), (∫ x, F w x ∂ν) =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(z₀, R), (z - w)⁻¹ • ∫ x, F z x ∂ν := by
    intro w hw
    have hinv : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere z₀ R) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.2 fun h => by
        rw [mem_sphere] at hz; rw [mem_ball, ← h, hz] at hw; exact lt_irrefl _ hw
    obtain ⟨B, hB⟩ := (isCompact_sphere z₀ (R : ℝ)).exists_bound_of_continuousOn hinv
    have hsw := circle_swap ν (fun z x => (z - w)⁻¹ • F z x) z₀ hR.le
      ((hinv.comp continuousOn_fst fun p hp => hp.1).smul (hc.mono (Set.prod_mono (hsph.trans hsub) le_rfl)))
      (M := B * M) fun z hz x => by
        rw [norm_smul]
        exact mul_le_mul (hB z hz) (hM z (hsph hz) x) (norm_nonneg _) ((norm_nonneg _).trans (hB z hz))
    have e1 : (∮ z in C(z₀, R), (z - w)⁻¹ • ∫ x, F z x ∂ν) = ∮ z in C(z₀, R), ∫ x, (z - w)⁻¹ • F z x ∂ν :=
      circleIntegral.integral_congr hR.le fun z _ => (integral_smul _ _).symm
    rw [e1, hsw]
    have e2 : ∀ x, (∮ z in C(z₀, R), (z - w)⁻¹ • F z x) = (2 * π * I : ℂ) • F w x := fun x =>
      ((hd x).mono hsub).circleIntegral_sub_inv_smul hw
    simp only [e2, integral_smul, smul_smul]
    rw [inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hev : (fun z => ∫ x, F z x ∂ν) =ᶠ[𝓝 z₀]
      (fun w => (2 * π * I : ℂ)⁻¹ • ∮ z in C(z₀, R), (z - w)⁻¹ • ∫ x, F z x ∂ν) :=
    Filter.eventually_of_mem (ball_mem_nhds z₀ hR) key
  exact (hps.analyticAt.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
end PositivityTheory.Rg.Rsw.L.LCfRel
