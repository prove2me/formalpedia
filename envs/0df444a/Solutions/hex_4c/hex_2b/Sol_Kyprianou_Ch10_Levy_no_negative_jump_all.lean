-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.no_negative_jump_all
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:41:36.106493+00:00
-- url     : https://prove2.me/submissions/21e91649-46d5-4ff5-a6fc-733edd0d51a0

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Xgauss Xlarge Xsmall Y L : ℝ≥0 → Ω₀ → ℝ}
    {G' : Set Ω₀} (hG'meas : MeasurableSet G') (hG'1 : P G' = 1)
    (hYeq : ∀ ω ∈ G', ∀ t, Y t ω = Xgauss t ω + Xlarge t ω + Xsmall t ω)
    (hYbad : ∀ ω ∈ G'ᶜ, ∀ t, Y t ω = 0)
    (hL : ∀ ω t, 0 < t →
      Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)))
    (hgauss_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xgauss s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hgauss_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xgauss s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xgauss t ω)
    (hlarge_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xlarge s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hlarge_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xlarge s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xlarge t ω)
    (hsmall_lim : ∀ ω ∈ G', ∀ t, 0 < t → ∃ l,
      Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l))
    (hsmall_sign : ∀ ω ∈ G', ∀ t, 0 < t → ∀ l,
      Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) →
        l ≤ Xsmall t ω) :
    ∀ (p : Ω₀ × ℝ) (t : ℝ≥0), 0 < t → p.2 + L t p.1 ≤ p.2 + Y t p.1 := by
  intro p t ht
  rcases p with ⟨ω, y⟩
  show y + L t ω ≤ y + Y t ω
  suffices h : L t ω ≤ Y t ω by linarith
  -- The left-neighbourhood filter at a positive time in ℝ≥0 is nontrivial.
  have hne : NeBot (nhdsWithin t (Set.Iio t)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff]
    intro o ho hto
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho t hto
    set δ : ℝ≥0 := min ⟨ε / 2, by linarith⟩ (t / 2) with hδdef
    have hδpos : 0 < δ := by
      apply lt_min
      · exact_mod_cast (show (0 : ℝ) < ε / 2 by linarith)
      · exact div_pos ht (by norm_num)
    have hδle : δ ≤ t := le_trans (min_le_right _ _)
      (div_le_self (zero_le : (0 : ℝ≥0) ≤ t) (by norm_num))
    have hδltε : (δ : ℝ) < ε := by
      have h1 : δ ≤ (⟨ε / 2, by linarith⟩ : ℝ≥0) := min_le_left _ _
      have h1' : (δ : ℝ) ≤ ε / 2 := by exact_mod_cast h1
      linarith
    have hmem : t - δ ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      have hcoe : ((t - δ : ℝ≥0) : ℝ) = (t : ℝ) - (δ : ℝ) := NNReal.coe_sub hδle
      have hδposR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
      rw [hcoe]
      have heq : (t : ℝ) - (δ : ℝ) - (t : ℝ) = -(δ : ℝ) := by ring
      rw [heq, abs_neg, abs_of_pos hδposR]
      exact hδltε
    have hlt : t - δ < t := by
      have hcoe : ((t - δ : ℝ≥0) : ℝ) = (t : ℝ) - (δ : ℝ) := NNReal.coe_sub hδle
      have hδposR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
      have h : ((t - δ : ℝ≥0) : ℝ) < (t : ℝ) := by rw [hcoe]; linarith
      exact_mod_cast h
    exact ⟨t - δ, hball hmem, hlt⟩
  by_cases hω : ω ∈ G'
  · obtain ⟨lg, hlg⟩ := hgauss_lim ω hω t ht
    obtain ⟨ll, hll⟩ := hlarge_lim ω hω t ht
    obtain ⟨ls, hls⟩ := hsmall_lim ω hω t ht
    have hsum : Tendsto (fun s => Xgauss s ω + Xlarge s ω + Xsmall s ω)
        (nhdsWithin t (Set.Iio t)) (nhds (lg + ll + ls)) :=
      (hlg.add hll).add hls
    have hLY : Tendsto (fun s => Y s ω)
        (nhdsWithin t (Set.Iio t)) (nhds (lg + ll + ls)) := by
      have hfun : (fun s => Y s ω)
          = fun s => Xgauss s ω + Xlarge s ω + Xsmall s ω :=
        funext fun s => hYeq ω hω s
      rw [hfun]
      exact hsum
    have hLeq : L t ω = lg + ll + ls :=
      tendsto_nhds_unique (hL ω t ht) hLY
    rw [hLeq, hYeq ω hω t]
    have h1 := hgauss_sign ω hω t ht lg hlg
    have h2 := hlarge_sign ω hω t ht ll hll
    have h3 := hsmall_sign ω hω t ht ls hls
    linarith
  · have hY0 : (fun s => Y s ω) = fun _ => 0 :=
      funext fun s => hYbad ω hω s
    have hT0 : Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds 0) := by
      rw [hY0]
      exact tendsto_const_nhds
    have hL0 : L t ω = 0 := tendsto_nhds_unique (hL ω t ht) hT0
    simp [hL0, hYbad ω hω t]
