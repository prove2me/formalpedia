-- Prove2me | solution 1 for LevelTowerAlt.Sg.isPsh_of_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:33:29.764344+00:00
-- url     : https://prove2.me/submissions/f4ebc0bf-1c2d-4d2b-9b0b-fa4a54280710

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_49.hex_d6.Thm_LevelTowerAlt_Sg_submean_of_small
import Theorems.hex_0b.hex_77.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_cA_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
namespace LevelTowerAlt.Sg
theorem _root_.solution {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℝ} (hc : ContinuousOn f U)
    (h : ∀ t0 ∈ U, ∃ (V : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ) (c : ℝ), IsOpen V ∧ t0 ∈ V ∧
      DifferentiableOn ℂ F V ∧ (∀ t ∈ V, F t ≠ 0) ∧ (∀ t ∈ V, 2 * log ‖F t‖ + c ≤ f t) ∧
      f t0 ≤ 2 * log ‖F t0‖ + c) : IsPsh U f := by
  refine ⟨hc.upperSemicontinuousOn, fun z w hd => ?_⟩
  have hl : Continuous fun ζ : ℂ => z + ζ • w := by fun_prop
  have hld : Differentiable ℂ fun ζ : ℂ => z + ζ • w := by fun_prop
  have hg : ContinuousOn (fun ζ : ℂ => f (z + ζ • w)) (closedBall 0 1) :=
    hc.comp hl.continuousOn fun ζ hζ => hd ζ (mem_closedBall_zero_iff.1 hζ)
  refine ⟨(hg.mono sphere_subset_closedBall).circleIntegrable zero_le_one, ?_⟩
  have := submean_of_small hg fun a ha => ?_
  · simpa using this
  obtain ⟨V, F, c, hVo, ht0, hF, hF0, hle, heq⟩ := h (z + a • w) (hd a (mem_ball_zero_iff.1 ha).le)
  have hW : IsOpen ((fun ζ : ℂ => z + ζ • w) ⁻¹' V ∩ ball 0 1) := (hVo.preimage hl).inter isOpen_ball
  obtain ⟨s0, hs0, hsub⟩ := Metric.isOpen_iff.1 hW a ⟨ht0, ha⟩
  refine ⟨s0, hs0, fun s hs hss => ?_⟩
  have hsub' := (closedBall_subset_ball hss).trans hsub
  have hφ : DifferentiableOn ℂ (fun ζ : ℂ => F (z + ζ • w)) ((fun ζ : ℂ => z + ζ • w) ⁻¹' V ∩ ball 0 1) :=
    hF.comp hld.differentiableOn fun ζ hζ => hζ.1
  have hH : InnerProductSpace.HarmonicOnNhd (fun ζ : ℂ => log ‖F (z + ζ • w)‖) (closedBall a |s|) := by
    intro ζ hζ
    rw [abs_of_pos hs] at hζ
    exact (hφ.analyticOnNhd hW ζ (hsub' hζ)).harmonicAt_log_norm (hF0 _ (hsub' hζ).1)
  have hav := hH.circleAverage_eq
  have i1 : CircleIntegrable (fun ζ : ℂ => log ‖F (z + ζ • w)‖) a s :=
    ContinuousOn.circleIntegrable'
      (fun ζ hζ => (hH ζ (sphere_subset_closedBall hζ)).1.continuousAt.continuousWithinAt)
  have i2 : CircleIntegrable (fun ζ : ℂ => 2 * log ‖F (z + ζ • w)‖) a s := i1.const_fun_smul (a := (2 : ℝ))
  have i3 : CircleIntegrable (fun _ : ℂ => c) a s := circleIntegrable_const _ _ _
  have i4 : CircleIntegrable (fun ζ : ℂ => f (z + ζ • w)) a s :=
    (hg.mono fun ζ hζ => ball_subset_closedBall (hsub' (sphere_subset_closedBall hζ)).2).circleIntegrable hs.le
  have hm : circleAverage (fun ζ : ℂ => 2 * log ‖F (z + ζ • w)‖ + c) a s ≤
      circleAverage (fun ζ : ℂ => f (z + ζ • w)) a s := by
    refine circleAverage_mono (i2.add i3) i4 fun ζ hζ => ?_
    rw [abs_of_pos hs] at hζ
    exact hle _ (hsub' (sphere_subset_closedBall hζ)).1
  rw [circleAverage_fun_add i2 i3, cA_mul, hav, circleAverage_const] at hm
  exact heq.trans hm
end LevelTowerAlt.Sg
