-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T22:30:42.194488+00:00
-- url     : https://prove2.me/submissions/956e1a05-bf0a-4c0a-9e61-1865fed3d23c

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (μ : ℕ → FiniteMeasure ℝ) (γ : FiniteMeasure ℝ) (a : ℕ → ℝ),
      MapClusterPt γ atTop μ →
      (∀ n : ℕ, (μ n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) →
      (γ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 →
      (∀ j : ℕ, Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(μ n : Measure ℝ)) atTop (𝓝 (a j))) →
      ∀ j : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(γ : Measure ℝ) = a j := by
  intro μ γ a hcl hsupp hγsupp hmom j
  -- The clamped power function, packaged as a bounded continuous function.
  have hbase_mem : ∀ u : ℝ, max 0 (min u 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    refine ⟨le_max_left 0 _, ?_⟩
    rw [max_le_iff]
    exact ⟨zero_le_one, min_le_right u 1⟩
  have hmem : ∀ u : ℝ, (max 0 (min u 1)) ^ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    exact ⟨pow_nonneg (hbase_mem u).1 j, pow_le_one₀ (hbase_mem u).1 (hbase_mem u).2⟩
  have hcont₀ : Continuous fun u : ℝ => (max 0 (min u 1)) ^ j :=
    (continuous_const.max (continuous_id.min continuous_const)).pow j
  let φ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun u : ℝ => (max 0 (min u 1)) ^ j, hcont₀⟩ 2 (by
    intro x y
    show dist ((max 0 (min x 1)) ^ j) ((max 0 (min y 1)) ^ j) ≤ 2
    rw [Real.dist_eq]
    have hx : |(max 0 (min x 1)) ^ j| ≤ 1 := by
      rw [abs_of_nonneg (hmem x).1]; exact (hmem x).2
    have hy : |(max 0 (min y 1)) ^ j| ≤ 1 := by
      rw [abs_of_nonneg (hmem y).1]; exact (hmem y).2
    calc |(max 0 (min x 1)) ^ j - (max 0 (min y 1)) ^ j|
        ≤ |(max 0 (min x 1)) ^ j| + |(max 0 (min y 1)) ^ j| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num)
  have hφ_apply : ∀ u : ℝ, φ u = (max 0 (min u 1)) ^ j := fun u => rfl
  -- Against a measure supported on [0,1], the set integral of u^j is the
  -- φ-integral over the whole space.
  have hInt : ∀ ν : FiniteMeasure ℝ, (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 →
      ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(ν : Measure ℝ) = ∫ u, φ u ∂(ν : Measure ℝ) := by
    intro ν hν
    have hae : ∀ᵐ u ∂(ν : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [MeasureTheory.ae_iff]
      exact hν
    have hrestr : (ν : Measure ℝ).restrict (Set.Icc 0 1) = (ν : Measure ℝ) :=
      Measure.restrict_eq_self_of_ae_mem hae
    show ∫ u, u ^ j ∂((ν : Measure ℝ).restrict (Set.Icc 0 1)) = ∫ u, φ u ∂(ν : Measure ℝ)
    rw [hrestr]
    apply integral_congr_ae
    filter_upwards [hae] with u hu
    rw [hφ_apply u, min_eq_left hu.2, max_eq_right hu.1]
  -- The moment convergence, transported to φ-integrals.
  have hmomφ : Tendsto (fun n : ℕ => ∫ u, φ u ∂(μ n : Measure ℝ)) atTop (𝓝 (a j)) := by
    have hfun : (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(μ n : Measure ℝ))
        = (fun n : ℕ => ∫ u, φ u ∂(μ n : Measure ℝ)) :=
      funext fun n => hInt (μ n) (hsupp n)
    rw [← hfun]
    exact hmom j
  -- The φ-integral functional is continuous on FiniteMeasure ℝ.
  have hcont : Continuous fun ν : FiniteMeasure ℝ => ∫ u, φ u ∂(ν : Measure ℝ) :=
    FiniteMeasure.continuous_integral_boundedContinuousFunction φ
  rw [hInt γ hγsupp]
  -- ε-argument: γ is frequently visited by μ n, while the moments converge.
  by_contra hne
  have hpos : (0 : ℝ) < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hfreq : ∃ᶠ n in atTop,
      |∫ u, φ u ∂(μ n : Measure ℝ) - ∫ u, φ u ∂(γ : Measure ℝ)|
        < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 := by
    apply hcl.frequently (p := fun ν : FiniteMeasure ℝ =>
      |∫ u, φ u ∂(ν : Measure ℝ) - ∫ u, φ u ∂(γ : Measure ℝ)|
        < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2)
    have hT : Tendsto (fun ν : FiniteMeasure ℝ => ∫ u, φ u ∂(ν : Measure ℝ)) (𝓝 γ)
        (𝓝 (∫ u, φ u ∂(γ : Measure ℝ))) := hcont.continuousAt
    have hmemγ : ∀ᶠ y in 𝓝 (∫ u, φ u ∂(γ : Measure ℝ)),
        |y - ∫ u, φ u ∂(γ : Measure ℝ)| < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 := by
      have hb : Metric.ball (∫ u, φ u ∂(γ : Measure ℝ))
          (|∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2) ∈ 𝓝 (∫ u, φ u ∂(γ : Measure ℝ)) :=
        Metric.ball_mem_nhds _ hpos
      filter_upwards [hb] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hev := hT.eventually hmemγ
    filter_upwards [hev] with ν hν
    exact hν
  have hev : ∀ᶠ n in atTop,
      |∫ u, φ u ∂(μ n : Measure ℝ) - a j| < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 := by
    have hmemj : ∀ᶠ y in 𝓝 (a j),
        |y - a j| < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 := by
      have hb : Metric.ball (a j) (|∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2) ∈ 𝓝 (a j) :=
        Metric.ball_mem_nhds _ hpos
      filter_upwards [hb] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hev := hmomφ.eventually hmemj
    filter_upwards [hev] with n hn
    exact hn
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  have htri : |∫ u, φ u ∂(γ : Measure ℝ) - a j|
      ≤ |∫ u, φ u ∂(γ : Measure ℝ) - ∫ u, φ u ∂(μ n : Measure ℝ)|
        + |∫ u, φ u ∂(μ n : Measure ℝ) - a j| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm (∫ u, φ u ∂(μ n : Measure ℝ)) (∫ u, φ u ∂(γ : Measure ℝ))] at hn1
  have hlt : |∫ u, φ u ∂(γ : Measure ℝ) - a j|
      < |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 + |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 :=
    lt_of_le_of_lt htri (add_lt_add hn1 hn2)
  rw [show |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2 + |∫ u, φ u ∂(γ : Measure ℝ) - a j| / 2
      = |∫ u, φ u ∂(γ : Measure ℝ) - a j| by ring] at hlt
  exact lt_irrefl _ hlt
