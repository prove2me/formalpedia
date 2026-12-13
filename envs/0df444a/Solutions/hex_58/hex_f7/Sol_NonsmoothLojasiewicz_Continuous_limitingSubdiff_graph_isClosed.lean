-- Prove2me | solution 1 for NonsmoothLojasiewicz.Continuous.limitingSubdiff_graph_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T03:20:18.675911+00:00
-- url     : https://prove2.me/submissions/7b21ab84-5e60-4ffb-a409-bde28e4947a8

import Mathlib
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff

open Filter Topology
open NonconvexSplitting.Shared

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hf : ∀ x, f x ≠ ⊥)
    (hdom : IsClosed {x | f x ≠ ⊤}) (hcont : ContinuousOn f {x | f x ≠ ⊤}) :
    IsClosed {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.2 ∈ NonconvexSplitting.Shared.LimitingSubdiff f p.1} := by
  apply IsSeqClosed.isClosed
  intro u p hu hup
  have h1 : Tendsto (fun k => (u k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hup
  have h2 : Tendsto (fun k => (u k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hup
  have hxdom : f p.1 ≠ ⊤ :=
    hdom.mem_of_tendsto h1 (Eventually.of_forall fun k => (hu k).1)
  have key : ∀ k : ℕ, ∃ y w : EuclideanSpace ℝ (Fin n), dist y (u k).1 < 1/((k:ℝ)+1) ∧
      dist w (u k).2 < 1/((k:ℝ)+1) ∧ IsRegularSubgrad f y w := by
    intro k
    obtain ⟨_, xs, vs, hxs, _, hvs, hreg⟩ := hu k
    have e1 : ∀ᶠ t in atTop, dist (xs t) (u k).1 < 1/((k:ℝ)+1) :=
      (Metric.tendsto_nhds.1 hxs) _ (by positivity)
    have e2 : ∀ᶠ t in atTop, dist (vs t) (u k).2 < 1/((k:ℝ)+1) :=
      (Metric.tendsto_nhds.1 hvs) _ (by positivity)
    obtain ⟨t, ht1, ht2⟩ := (e1.and e2).exists
    exact ⟨xs t, vs t, ht1, ht2, hreg t⟩
  choose y w hy hw hreg using key
  have hz : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ty : Tendsto y atTop (𝓝 p.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) (by
      have := hz.add (tendsto_iff_dist_tendsto_zero.1 h1)
      rwa [zero_add] at this)
    calc dist (y k) p.1 ≤ dist (y k) (u k).1 + dist (u k).1 p.1 := dist_triangle _ _ _
      _ ≤ 1/((k:ℝ)+1) + dist (u k).1 p.1 := by linarith [hy k]
  have tw : Tendsto w atTop (𝓝 p.2) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) (by
      have := hz.add (tendsto_iff_dist_tendsto_zero.1 h2)
      rwa [zero_add] at this)
    calc dist (w k) p.2 ≤ dist (w k) (u k).2 + dist (u k).2 p.2 := dist_triangle _ _ _
      _ ≤ 1/((k:ℝ)+1) + dist (u k).2 p.2 := by linarith [hw k]
  have tf : Tendsto (fun k => f (y k)) atTop (𝓝 (f p.1)) := by
    have hc := hcont p.1 hxdom
    refine hc.tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨ty, Eventually.of_forall fun k => (hreg k).1⟩
  exact ⟨hxdom, y, w, ty, tf, tw, hreg⟩
