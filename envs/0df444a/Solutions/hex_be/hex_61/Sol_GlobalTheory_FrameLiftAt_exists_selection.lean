-- Prove2me | solution 1 for GlobalTheory.FrameLiftAt.exists_selection
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:15.513351+00:00
-- url     : https://prove2.me/submissions/c035eefd-88e1-40cf-8810-e982732b15e9

import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
open Topology Filter Metric

theorem solution {X Y : Type} [MetricSpace X] [PseudoMetricSpace Y]
    (R : X → Y → Prop) (B : Set X) (b₀ : X) (x₀ : Y)
    (hB : B ∈ 𝓝 b₀) (h0 : R b₀ x₀) (hne : ∀ b ∈ B, ∃ x, R b x)
    (hl : ∀ V ∈ 𝓝 x₀, ∀ᶠ b in 𝓝 b₀, ∃ x ∈ V, R b x) :
    ∃ f : X → Y, (∀ b ∈ B, R b (f b)) ∧ ContinuousAt f b₀ := by
  classical
  have hsel (b : X) (hb : b ∈ B) (hbb : b ≠ b₀) :
      ∃ x : Y, R b x ∧
        dist x x₀ < infDist x₀ {x : Y | R b x} + dist b b₀ := by
    have hs : ({x : Y | R b x} : Set Y).Nonempty := hne b hb
    have hpos : 0 < dist b b₀ := dist_pos.mpr hbb
    obtain ⟨x, hx, hxd⟩ := (infDist_lt_iff hs).mp
      (lt_add_of_pos_right (infDist x₀ {x : Y | R b x}) hpos)
    exact ⟨x, hx, by simpa only [dist_comm] using hxd⟩
  let f : X → Y := fun b =>
    if hb : b ∈ B then
      if hbb : b = b₀ then x₀ else (hsel b hb hbb).choose
    else x₀
  have hf0 : f b₀ = x₀ := by simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro b hb
    by_cases hbb : b = b₀
    · subst b
      simpa only [hf0] using h0
    · simpa only [f, dif_pos hb, dif_neg hbb] using (hsel b hb hbb).choose_spec.1
  · apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hnear := hl (ball x₀ (ε / 2)) (ball_mem_nhds x₀ hhalf)
    filter_upwards [hnear, ball_mem_nhds b₀ hhalf] with b hbnear hbclose
    rw [hf0]
    by_cases hb : b ∈ B
    · by_cases hbb : b = b₀
      · subst b
        simpa only [hf0, dist_self] using hε
      · obtain ⟨x, hxball, hxR⟩ := hbnear
        have hinf : infDist x₀ {x : Y | R b x} < ε / 2 := by
          apply lt_of_le_of_lt (infDist_le_dist_of_mem hxR)
          simpa only [mem_ball, dist_comm] using hxball
        have hfd : dist (f b) x₀ < infDist x₀ {x : Y | R b x} + dist b b₀ := by
          simpa only [f, dif_pos hb, dif_neg hbb] using (hsel b hb hbb).choose_spec.2
        calc
          dist (f b) x₀ < infDist x₀ {x : Y | R b x} + dist b b₀ := hfd
          _ < ε / 2 + ε / 2 := add_lt_add hinf hbclose
          _ = ε := add_halves ε
    · simpa only [f, dif_neg hb, dist_self] using hε

#print axioms solution
