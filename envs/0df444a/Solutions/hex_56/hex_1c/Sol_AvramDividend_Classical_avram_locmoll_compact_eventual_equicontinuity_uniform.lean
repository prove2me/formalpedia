-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_compact_eventual_equicontinuity_uniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:19:50.599155+00:00
-- url     : https://prove2.me/submissions/5f140e9a-4646-4a9f-a1fc-bf86bf5cd263

import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    {ι : Type*} (l : Filter ι) (S : Set ℝ) (hS : IsCompact S)
    (F : ι → ℝ → ℝ) (G : ℝ → ℝ)
    (hG : ContinuousOn G S)
    (hp : ∀ x ∈ S, Tendsto (fun i => F i x) l (𝓝 (G x)))
    (he : ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ i in l,
      ∀ x ∈ S, ∀ y ∈ S, dist x y < d → |F i x - F i y| < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ S, |F i x-G x| < ε := by
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨d, hd, hFd⟩ := he (ε / 3) hthird
  obtain ⟨r, hr, hGr⟩ :=
    Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hG)
      (ε / 3) hthird
  obtain ⟨K, hKS, hK, hcover⟩ :=
    hS.finite_cover_balls (lt_min hd hr)
  have hnet : ∀ᶠ i in l, ∀ y ∈ K, |F i y - G y| < ε / 3 := by
    apply (Filter.eventually_all_finite hK).2
    intro y hy
    have h := (Metric.tendsto_nhds.mp (hp y (hKS hy))) (ε / 3) hthird
    simpa only [Real.dist_eq] using h
  filter_upwards [hFd, hnet] with i hi hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hdist : dist x y < min d r := hxy
  have h1 := hi x hx y (hKS hy) (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 := hn y hy
  have h3 := hGr y (hKS hy) x hx
    (by rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq] at h3
  calc
    |F i x - G x| = |(F i x - F i y) + (F i y - G y + (G y - G x))| := by
      congr 1
      ring
    _ ≤ |F i x - F i y| + |F i y - G y + (G y - G x)| := abs_add_le _ _
    _ ≤ |F i x - F i y| + (|F i y - G y| + |G y - G x|) := by
      gcongr
      exact abs_add_le _ _
    _ < ε := by linarith
