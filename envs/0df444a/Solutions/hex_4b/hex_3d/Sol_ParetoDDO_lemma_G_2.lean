-- Prove2me | solution 1 for ParetoDDO.lemma_G_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:04:17.03742+00:00
-- url     : https://prove2.me/submissions/5f31f293-257c-4ee0-8fac-aec1cd0902c4

import Mathlib
import Definitions.hex_5f.hex_27.Def_ParetoDDO_Setting

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ParetoDDO

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Set (Vec n)) (hZ : IsCompact Z) (z : ℕ → Ω → Vec n)
    (hzZ : ∀ T, 1 ≤ T → ∀ ω, z T ω ∈ Z) :
    ∃ zinf ∈ Z, ∀ ρ : ℝ, 0 < ρ → 0 < limsup (fun T => μ {ω | ‖z T ω - zinf‖ < ρ}) atTop := by
  by_contra h
  push_neg at h
  choose! ρ hρ hlim using h
  obtain ⟨t, ht⟩ := hZ.elim_nhds_subcover' (fun x _ => Metric.ball x (ρ x))
    (fun x hx => Metric.ball_mem_nhds x (hρ x hx))
  have htend : ∀ x ∈ t, Tendsto (fun T => μ {ω | ‖z T ω - (x : Vec n)‖ < ρ x}) atTop (𝓝 0) := by
    intro x _
    have h0 : limsup (fun T => μ {ω | ‖z T ω - (x : Vec n)‖ < ρ x}) atTop = 0 :=
      le_antisymm (hlim x x.2) bot_le
    exact tendsto_of_le_liminf_of_limsup_le bot_le h0.le
  have hsum : Tendsto (fun T => ∑ x ∈ t, μ {ω | ‖z T ω - (x : Vec n)‖ < ρ x}) atTop (𝓝 0) := by
    have := tendsto_finset_sum t htend
    simpa using this
  have hge : ∀ᶠ T in atTop, (1 : ℝ≥0∞) ≤ ∑ x ∈ t, μ {ω | ‖z T ω - (x : Vec n)‖ < ρ x} := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    calc (1 : ℝ≥0∞) = μ Set.univ := by simp
      _ ≤ μ (⋃ x ∈ t, {ω | ‖z T ω - (x : Vec n)‖ < ρ x}) := by
        apply measure_mono
        intro ω _
        have := ht (hzZ T hT ω)
        simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at this ⊢
        exact this
      _ ≤ ∑ x ∈ t, μ {ω | ‖z T ω - (x : Vec n)‖ < ρ x} := measure_biUnion_finset_le _ _
  have : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hsum hge
  simp at this
