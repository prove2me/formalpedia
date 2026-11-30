-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:45:35.837057+00:00
-- url     : https://prove2.me/submissions/c9a5610e-b07e-4c08-b202-2c40219a7ea2

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Theorems.hex_12.hex_80.Thm_PositivityTheory_UnitarySelfGeneration_GMon_update_mem
import Theorems.hex_d4.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_left
import Theorems.hex_89.hex_8b.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution {G : (Fin e → ℂ) → ℂ} {r : ℝ} (S : Finset (Fin e)) (i : Fin e) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (hne : ∀ z ∈ ball (0 : Fin e → ℂ) r, z i ≠ 0 → (∀ j ∈ S, j ≠ i → z j ≠ 0) → G z ≠ 0)
    {b : Fin e → ℂ} (hb : b ∈ ball (0 : Fin e → ℂ) r) (hbS : ∀ j ∈ S, j ≠ i → b j ≠ 0) (hb0 : G b = 0) :
    ∀ z ∈ ball (0 : Fin e → ℂ) r, z i = 0 → G z = 0 := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hb
  have hbi : b i = 0 := by
    by_contra h
    exact hne b hb h hbS hb0
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith

  have hcont : ∀ t ∈ sphere (0 : ℂ) ρ,
      ContinuousAt (fun p : (Fin e → ℂ) × ℂ => G (Function.update p.1 i p.2)) (b, t) := by
    intro t ht
    have h1 : ‖t‖ < r := by rw [mem_sphere_zero_iff_norm.mp ht]; exact hρr
    refine ContinuousAt.comp (hG _ (update_mem hb i h1)).continuousAt ?_
    exact (continuous_fst.update i continuous_snd).continuousAt
  have hpos : ∀ t ∈ sphere (0 : ℂ) ρ, G (Function.update b i t) ≠ 0 := by
    intro t ht
    have h0 : ‖t‖ = ρ := mem_sphere_zero_iff_norm.mp ht
    refine hne _ (update_mem hb i (h0 ▸ hρr)) ?_ fun j hj hji => ?_
    · simp only [Function.update_self]
      rintro rfl
      simp at h0
      linarith
    · rw [Function.update_of_ne hji]; exact hbS j hj hji
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn
    (f := fun t => ‖G (Function.update b i t)‖) (NormedSpace.sphere_nonempty.mpr hρ0.le)
    (fun t ht => ((hcont t ht).comp (f := fun t => (b, t))
      (by fun_prop)).norm.continuousWithinAt)
  set δ : ℝ := ‖G (Function.update b i t₀)‖ / 2 with hδ
  have hδ0 : 0 < δ := half_pos (norm_pos_iff.mpr (hpos t₀ ht₀))
  have hev : ∀ᶠ w in 𝓝 b, ∀ t ∈ sphere (0 : ℂ) ρ, δ < ‖G (Function.update w i t)‖ := by
    refine (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hcont t ht).norm.eventually (lt_mem_nhds ?_)
    have : ‖G (Function.update b i t₀)‖ ≤ ‖G (Function.update b i t)‖ := hmin ht
    simp only
    linarith
  have hU := analyticAt_update_left i 0 b
  have hbb : Function.update b i 0 = b := by rw [← hbi, Function.update_eq_self]
  have hsmall : ∀ᶠ w in 𝓝 b, ‖G (Function.update w i 0)‖ < δ := by
    have : ContinuousAt (fun w => G (Function.update w i 0)) b :=
      ContinuousAt.comp (by rw [hbb]; exact (hG b hb).continuousAt) hU.continuousAt
    refine this.norm.eventually (gt_mem_nhds ?_)
    simp only [hbb, hb0, norm_zero]
    exact hδ0
  have hSev : ∀ᶠ w in 𝓝 b, ∀ j ∈ S, j ≠ i → w j ≠ 0 := by
    refine (S.eventually_all).mpr fun j hj => ?_
    by_cases hji : j = i
    · exact Eventually.of_forall fun w h => absurd hji h
    · filter_upwards [(continuous_apply j).continuousAt.eventually_ne (hbS j hj hji)] with w hw _ using hw
  have hzero : ∀ᶠ w in 𝓝 b, G (Function.update w i 0) = 0 := by
    filter_upwards [hev, hsmall, hSev, isOpen_ball.mem_nhds hb] with w h1 h2 h3 h4
    by_contra hw
    have hnz : ∀ t ∈ closedBall (0 : ℂ) ρ, G (Function.update w i t) ≠ 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · rw [ht0]; exact hw
      · refine hne _ (update_mem h4 i (lt_of_le_of_lt (mem_closedBall_zero_iff.mp ht) hρr))
          (by simpa using ht0) fun j hj hji => ?_
        rw [Function.update_of_ne hji]; exact h3 j hj hji
    have hd : DifferentiableOn ℂ (fun t => (G (Function.update w i t))⁻¹) (closedBall (0 : ℂ) ρ) := by
      intro t ht
      refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.inv ?_ (hnz t ht))
      exact (AnalyticAt.comp (hG _ (update_mem h4 i (lt_of_le_of_lt (mem_closedBall_zero_iff.mp ht) hρr)))
        (analyticAt_update_right i w t)).differentiableAt
    have hdc : DiffContOnCl ℂ (fun t => (G (Function.update w i t))⁻¹) (ball (0 : ℂ) ρ) := by
      apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ hρ0.ne']
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := δ⁻¹)
      (fun t ht => by
        rw [frontier_ball _ hρ0.ne'] at ht
        rw [norm_inv]
        exact inv_anti₀ hδ0 (h1 t ht).le) (z := 0) (subset_closure (mem_ball_self hρ0))
    rw [norm_inv] at hle
    have := inv_strictAnti₀ (norm_pos_iff.mpr hw) h2
    linarith
  have han : AnalyticOnNhd ℂ (fun w => G (Function.update w i 0)) (ball 0 r) := fun w hw =>
    AnalyticAt.comp (hG _ (update_mem hw i (by simpa using hr))) (analyticAt_update_left i 0 w)
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hb hzero
  intro z hz hzi
  have := hall hz
  simp only [Pi.zero_apply] at this
  rwa [show Function.update z i 0 = z by rw [← hzi, Function.update_eq_self]] at this
end PositivityTheory.UnitarySelfGeneration.GMon
