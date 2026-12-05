-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.reg_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:42.705587+00:00
-- url     : https://prove2.me/submissions/321c36c9-c792-48f3-b96b-b2819cd7c137

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
theorem solution (hh : Continuous h) (hS : S ∈ 𝓝 s₀) (hd : ∀ x, DifferentiableOn ℂ (g · x) S) (hc : ∀ s ∈ S, Continuous (g s))
    (hg : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ S, ∀ x, ‖g s x‖ ≤ C * h x ^ N) : Reg h g s₀ := by
  refine ⟨interior S, interior_mem_nhds.2 hS, fun x => (hd x).mono interior_subset, fun y hy => ContinuousAt.continuousWithinAt ?_,
    hg.imp fun _ => .imp fun _ b s hs => b s (interior_subset hs)⟩
  obtain ⟨C, N, hC⟩ := hg
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy.1)
  have : Tendsto (fun z : ℂ × X => g z.1 z.2 - g y.1 z.2) (𝓝 y) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z => 2 * (C * h z.2 ^ N) / r * dist z.1 y.1) ?_ ?_
    · filter_upwards [continuous_fst.continuousAt.eventually (ball_mem_nhds y.1 r0)] with z hz
      rw [← dist_eq_norm]
      refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := (g · z.2)) ((hd z.2).mono hr) (fun s hs => ?_) hz
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hC s (hr hs) _) (hC _ (hr (mem_ball_self r0)) _))
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  simpa [ContinuousAt] using this.add ((hc _ (interior_subset hy.1)).comp continuous_snd).continuousAt
