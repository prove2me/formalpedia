-- Prove2me | solution 1 for GlobalTheory.HorizontalChange.eventually_eq_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:41:57.546525+00:00
-- url     : https://prove2.me/submissions/52c03e50-183d-45b1-af35-b53eb319f308

import Mathlib

noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder

theorem solution {E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [Fintype K]
    (F : E × (J → ℝ) → (K → ℝ)) (v₀ : E) (x₀ : J → ℝ)
    (h : ∀ᶠ Q in 𝓝 (v₀, x₀), ContinuousAt F Q ∧
      ((∀ i, ∃ r : ℚ, Q.2 i = r) → ∀ i, ∃ r : ℚ, F Q i = r)) :
    ∀ᶠ v in 𝓝 v₀, F (v, x₀) = F (v₀, x₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  set S : Set (J → ℝ) := {q | ∀ i, ∃ t : ℚ, q i = t} with hSdef
  have hS : Dense S := by
    have : S = Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ)) := by
      ext q; simp [S, Set.mem_pi, eq_comm]
    rw [this]; exact dense_pi _ (fun _ _ => Rat.denseRange_cast)
  have hconst : ∀ q ∈ S, dist q x₀ < r → ∀ v, dist v v₀ < r → F (v, q) = F (v₀, q) := by
    intro q hq hqd v hv
    funext i
    have hP : ∀ v' ∈ Metric.ball v₀ r, ContinuousAt F (v', q) ∧ ∃ t : ℚ, F (v', q) i = t := by
      intro v' hv'
      have := hball (y := (v', q)) (by rw [Prod.dist_eq]; exact max_lt hv' hqd)
      exact ⟨this.1, this.2 hq i⟩
    set g : E → ℝ := fun v' => F (v', q) i
    have hg : ContinuousOn g (Metric.ball v₀ r) := by
      intro v' hv'
      have hc : ContinuousAt (fun v'' : E => F (v'', q)) v' :=
        (hP v' hv').1.comp (f := fun v'' : E => (v'', q)) (continuousAt_id.prodMk continuousAt_const)
      exact ((continuous_apply i).continuousAt.comp hc).continuousWithinAt
    have hpc := (convex_ball v₀ r).isPreconnected.image g hg
    have hv0 : v₀ ∈ Metric.ball v₀ r := Metric.mem_ball_self hr
    have hv' : v ∈ Metric.ball v₀ r := hv
    by_contra hne
    have key : ∀ a b, a ∈ g '' Metric.ball v₀ r → b ∈ g '' Metric.ball v₀ r → a < b → False := by
      intro a b ha hb hab
      obtain ⟨t, ht, h1, h2⟩ := exists_irrational_btwn hab
      obtain ⟨w, hw, rfl⟩ := hpc.Icc_subset ha hb ⟨h1.le, h2.le⟩
      obtain ⟨s, hs⟩ := (hP w hw).2
      exact ht ⟨s, hs.symm⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key _ _ ⟨v, hv', rfl⟩ ⟨v₀, hv0, rfl⟩ hlt
    · exact key _ _ ⟨v₀, hv0, rfl⟩ ⟨v, hv', rfl⟩ hlt
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun {v} hv => ?_⟩
  have : (𝓝[S] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS.closure_eq ▸ Set.mem_univ x₀)
  have hc1 : ContinuousAt F (v, x₀) :=
    (hball (y := (v, x₀)) (by rw [Prod.dist_eq, dist_self]; exact max_lt hv hr)).1
  have hc0 : ContinuousAt F (v₀, x₀) :=
    (hball (y := (v₀, x₀)) (by rw [dist_self]; exact hr)).1
  have t1 : Tendsto (fun q => F (v, q)) (𝓝[S] x₀) (𝓝 (F (v, x₀))) :=
    (hc1.comp (f := fun q : J → ℝ => (v, q)) (continuousAt_const.prodMk continuousAt_id)).mono_left nhdsWithin_le_nhds
  have t0 : Tendsto (fun q => F (v₀, q)) (𝓝[S] x₀) (𝓝 (F (v₀, x₀))) :=
    (hc0.comp (f := fun q : J → ℝ => (v₀, q)) (continuousAt_const.prodMk continuousAt_id)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq t1 t0 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr)] with q hq hqd
  exact hconst q hq hqd v hv
