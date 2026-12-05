-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discounted_overshoot_tilt_analytic_continuation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:43.705317+00:00
-- url     : https://prove2.me/submissions/f4a3e3b7-fdf3-4ba1-8312-9bef0592c430

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology

/-- Continue the discounted overshoot identity in the tilt (not the
    calendar discount). Clearing the root denominator removes its pole
    before the real-analytic identity theorem is applied. -/
theorem solution (L ψ I : ℝ → ℝ) (p φ x W : ℝ) (hφ : 0 < φ)
    (hL : AnalyticOnNhd ℝ L (Ioi 0)) (hψ : AnalyticOnNhd ℝ ψ (Ioi 0))
    (hI : AnalyticOnNhd ℝ I (Ioi 0))
    (hBelow : ∀ c : ℝ, 0 < c → c < φ →
      L c = Real.exp (c*x) * (1 + (p-ψ c) * I c) - ((p-ψ c)/(φ-c))*W) :
    ∀ c : ℝ, 0 < c → (φ-c) * (L c - Real.exp (c*x) * (1 + (p-ψ c)*I c)) + (p-ψ c)*W = 0 := by
  let F : ℝ → ℝ := fun c => (φ-c) * (L c - Real.exp (c*x) * (1 + (p-ψ c)*I c)) + (p-ψ c)*W
  have hF : AnalyticOnNhd ℝ F (Ioi 0) := by
    intro c hc
    have hE : AnalyticAt ℝ (fun z : ℝ => Real.exp (z*x)) c := by
      rw [Real.exp_eq_exp_ℝ]
      have hlin : AnalyticAt ℝ (fun z : ℝ => z*x) c := by
        change AnalyticAt ℝ ((id : ℝ → ℝ) * fun _ => x) c
        exact analyticAt_id.mul analyticAt_const
      simpa only [Function.comp_def] using (NormedSpace.exp_analytic (𝕂 := ℝ) (c*x)).comp (f := fun z : ℝ => z*x) (x := c) hlin
    have hQ : AnalyticAt ℝ (fun z : ℝ => p-ψ z) c := analyticAt_const.sub (hψ c hc)
    exact ((analyticAt_const.sub analyticAt_id).mul ((hL c hc).sub
      (hE.mul (analyticAt_const.add (hQ.mul (hI c hc)))))).add (hQ.mul analyticAt_const)
  let z := φ / 2
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hzφ : z < φ := by dsimp [z]; linarith
  have hZ : F =ᶠ[𝓝 z] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hz0 hzφ] with c hc
    dsimp [F]
    rw [hBelow c hc.1 hc.2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc.2)]
    ring
  intro c hc
  exact hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_Ioi (0 : ℝ)).isPreconnected hz0 hZ hc
