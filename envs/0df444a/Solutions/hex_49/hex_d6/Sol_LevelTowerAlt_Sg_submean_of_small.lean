-- Prove2me | solution 1 for LevelTowerAlt.Sg.submean_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:51.106326+00:00
-- url     : https://prove2.me/submissions/493d352e-c3b1-4fbe-9227-c970718a7f8d

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_0b.hex_77.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_cA_mul
import Theorems.hex_51.hex_82.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_circleAverage_norm_sub_sq
import Theorems.hex_f3.hex_2d.Thm_ReciprocityTheory_AnForm_A_poisson_ext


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
theorem _root_.solution {g : ℂ → ℝ} (hc : ContinuousOn g (closedBall 0 1))
    (h : ∀ a ∈ ball (0 : ℂ) 1, ∃ s0 > 0, ∀ s, 0 < s → s < s0 → g a ≤ circleAverage g a s) :
    g 0 ≤ circleAverage g 0 1 := by
  obtain ⟨Φ, hΦc, hΦs, hΦ0, hΦm⟩ := poisson_ext one_pos (hc.mono sphere_subset_closedBall)
  rw [← hΦ0]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let k : ℂ → ℝ := fun ζ => g ζ - Φ ζ + δ * ‖ζ - 0‖ ^ 2
  have hq : Continuous fun ζ : ℂ => δ * ‖ζ - 0‖ ^ 2 := by fun_prop
  have hkc : ContinuousOn k (closedBall 0 1) := (hc.sub hΦc).add hq.continuousOn
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hkc
  have h0 : k 0 ≤ k a := hmax (by simp)
  rcases (mem_closedBall.1 ha).lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨s0, hs0, hs⟩ := h a hlt
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s < s0 ∧ s < 1 - dist a 0 :=
      ⟨min s0 (1 - dist a 0) / 2, by have := lt_min hs0 (sub_pos.2 hlt); linarith,
        by have := lt_min hs0 (sub_pos.2 hlt); have := min_le_left s0 (1 - dist a 0); linarith,
        by have := lt_min hs0 (sub_pos.2 hlt); have := min_le_right s0 (1 - dist a 0); linarith⟩
    have hsub : closedBall a s ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball' (by linarith)
    have hsph : sphere a s ⊆ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall.trans (hsub.trans ball_subset_closedBall)
    have i1 : CircleIntegrable g a s := (hc.mono hsph).circleIntegrable hs1.le
    have i2 : CircleIntegrable Φ a s := (hΦc.mono hsph).circleIntegrable hs1.le
    have i3 : CircleIntegrable (fun ζ : ℂ => δ * ‖ζ - 0‖ ^ 2) a s := hq.continuousOn.circleIntegrable hs1.le
    have hle : circleAverage k a s ≤ k a := by
      apply circleAverage_mono_on_of_le_circle ((hkc.mono hsph).circleIntegrable hs1.le)
      intro x hx
      rw [abs_of_pos hs1] at hx
      exact hmax (hsph hx)
    have e1 : circleAverage k a s = circleAverage (fun ζ => g ζ - Φ ζ) a s +
        circleAverage (fun ζ : ℂ => δ * ‖ζ - 0‖ ^ 2) a s := circleAverage_fun_add (i1.sub i2) i3
    rw [e1, circleAverage_fun_sub i1 i2, cA_mul, circleAverage_norm_sub_sq a 0 hs1.le, hΦm a s hs1 hsub] at hle
    have h1 := hs s hs1 hs2
    have h2 : 0 < δ * s ^ 2 := by positivity
    have h3 : k a = g a - Φ a + δ * ‖a - 0‖ ^ 2 := rfl
    rw [h3] at hle
    linarith
  · have h1 : Φ a = g a := hΦs a heq
    have h2 : ‖a - 0‖ = 1 := by rwa [dist_eq_norm] at heq
    have h3 : k a = g a - Φ a + δ * ‖a - 0‖ ^ 2 := rfl
    have h4 : k 0 = g 0 - Φ 0 + δ * ‖(0 : ℂ) - 0‖ ^ 2 := rfl
    rw [h3, h4, h1, h2] at h0
    simp at h0
    linarith
end LevelTowerAlt.Sg
