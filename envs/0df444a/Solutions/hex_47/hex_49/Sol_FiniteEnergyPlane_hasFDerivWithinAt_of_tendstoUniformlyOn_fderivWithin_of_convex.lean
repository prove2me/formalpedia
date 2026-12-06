-- Prove2me | solution 1 for FiniteEnergyPlane.hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:48:15.055174+00:00
-- url     : https://prove2.me/submissions/5642209f-98c6-4af8-96b4-b718f1da7651

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformConvergence



namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Derivative of a limit on a convex set. Let `fₙ` be differentiable on a convex set `s`, with
`fₙ → g` pointwise on `s` and with derivatives within `s` converging uniformly on `s` to a map `L`
that is continuous on `s`. Then `g` has derivative `L x` within `s` at every `x ∈ s`. -/
theorem hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex_aux
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set F} (hs : Convex ℝ s) (f : ℕ → F → E) (g : F → E) (L : F → F →L[ℝ] E)
    (hf : ∀ n, DifferentiableOn ℝ (f n) s)
    (hL : TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) s) L atTop s)
    (hLc : ContinuousOn L s)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : F} (hx : x ∈ s) :
    HasFDerivWithinAt g (L x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := by linarith
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hLc x hx) (c / 2) hc2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hL (c / 2) hc2)
  have hmem : s ∩ ball x δ ∈ 𝓝[s] x :=
    inter_mem_nhdsWithin s (ball_mem_nhds x hδ)
  filter_upwards [hmem] with y hy
  set t := s ∩ ball x δ with ht
  have htc : Convex ℝ t := hs.inter (convex_ball x δ)
  have hxt : x ∈ t := ⟨hx, mem_ball_self hδ⟩
  have key : ∀ n ≥ N, ‖f n y - f n x - L x (y - x)‖ ≤ c * ‖y - x‖ := by
    intro n hn
    refine htc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := fun z => fderivWithin ℝ (f n) s z) (fun z hz => ?_) (fun z hz => ?_) hxt hy
    · exact ((hf n z hz.1).hasFDerivWithinAt).mono inter_subset_left
    · have h1 : dist (L z) (fderivWithin ℝ (f n) s z) < c / 2 := hN n hn z hz.1
      have h2 : dist (L z) (L x) < c / 2 := hcont hz.1 (mem_ball.1 hz.2)
      rw [dist_eq_norm] at h1 h2
      calc ‖fderivWithin ℝ (f n) s z - L x‖
          = ‖(L z - L x) - (L z - fderivWithin ℝ (f n) s z)‖ := by congr 1; abel
        _ ≤ ‖L z - L x‖ + ‖L z - fderivWithin ℝ (f n) s z‖ := norm_sub_le _ _
        _ ≤ c := by linarith
  have hlim : Tendsto (fun n => f n y - f n x - L x (y - x)) atTop
      (𝓝 (g y - g x - L x (y - x))) :=
    ((hg y hy.1).sub (hg x hx)).sub tendsto_const_nhds
  exact le_of_tendsto hlim.norm (eventually_atTop.2 ⟨N, key⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set

theorem solution
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set F} (hs : Convex ℝ s) (f : ℕ → F → E) (g : F → E) (L : F → F →L[ℝ] E)
    (hf : ∀ n, DifferentiableOn ℝ (f n) s)
    (hL : TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) s) L atTop s)
    (hLc : ContinuousOn L s)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : F} (hx : x ∈ s) :
    HasFDerivWithinAt g (L x) s x :=
  hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex_aux hs f g L hf hL hLc hg hx
