-- Prove2me | solution 1 for NatInvMeasMWU.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:14:58.294986+00:00
-- url     : https://prove2.me/submissions/de894578-6ff1-4d52-8561-c40eacd75c70

import Mathlib

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace T42Aux

/-- Convex half of Theorem 4.2. -/
theorem convex_part {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Set E} (hXc : IsCompact X) (hXconv : Convex ℝ X)
    (f : X → X) (hf : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving f μ μ) (p : X)
    (havg : ∀ᵐ x ∂μ, Tendsto
      (fun m : ℕ => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, ((f^[k] x : X) : E)) atTop (𝓝 (p : E)))
    (O : E → ℝ) (hO : ContinuousOn O X) (hconv : ConvexOn ℝ X O) :
    O p ≤ ∫ x, O x ∂μ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  set g : X → ℝ := fun x => O x with hg_def
  have hg : Continuous g := hO.domRestrict
  obtain ⟨C, hC⟩ := hXc.exists_bound_of_continuousOn hO
  have hgC : ∀ x : X, ‖g x‖ ≤ C := fun x => hC x x.2
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hgC)
  -- invariance of the integral under iterates
  have hinv : ∀ k : ℕ, ∫ x, g (f^[k] x) ∂μ = ∫ x, g x ∂μ := by
    intro k
    have hk := hμ.iterate k
    have := integral_map (μ := μ) (hf.iterate k).measurable.aemeasurable
      (f := g) (by rw [hk.map_eq]; exact hg.aestronglyMeasurable)
    rw [← this, hk.map_eq]
  -- averages
  set A : ℕ → X → E := fun m x => ((m : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (m + 1), ((f^[k] x : X) : E)
    with hA_def
  have hAmem : ∀ m x, A m x ∈ X := by
    intro m x
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : A m x = ∑ k ∈ Finset.range (m + 1), ((m : ℝ) + 1)⁻¹ • ((f^[k] x : X) : E) := by
      simp [hA_def, Finset.smul_sum]
    rw [this]
    refine hXconv.sum_mem (fun i _ => by positivity) ?_ (fun i _ => (f^[i] x).2)
    simp [Finset.sum_const, Finset.card_range]
    field_simp
  have hAcont : ∀ m, Continuous (A m) := by
    intro m
    refine Continuous.const_smul (continuous_finsetSum _ fun k _ => ?_) _
    exact continuous_subtype_val.comp (hf.iterate k)
  set B : ℕ → X → X := fun m x => ⟨A m x, hAmem m x⟩ with hB_def
  have hBcont : ∀ m, Continuous (B m) := fun m => (hAcont m).subtype_mk _
  -- Jensen
  have hjensen : ∀ m x, g (B m x) ≤ ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), g (f^[k] x) := by
    intro m x
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h := hconv.map_sum_le (t := Finset.range (m + 1)) (w := fun _ => ((m : ℝ) + 1)⁻¹)
      (p := fun k => ((f^[k] x : X) : E)) (fun i _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_range]; field_simp) (fun i _ => (f^[i] x).2)
    have e1 : (B m x : E) = ∑ k ∈ Finset.range (m + 1), ((m : ℝ) + 1)⁻¹ • ((f^[k] x : X) : E) := by
      simp [hB_def, hA_def, Finset.smul_sum]
    simp only [hg_def, e1]
    refine h.trans (le_of_eq ?_)
    simp [smul_eq_mul, Finset.mul_sum]
  -- integral of the average equals the integral of g
  have hint_avg : ∀ m : ℕ, ∫ x, ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), g (f^[k] x) ∂μ
      = ∫ x, g x ∂μ := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    · intro k _
      exact Integrable.of_bound (hg.comp (hf.iterate k)).aestronglyMeasurable C
        (Eventually.of_forall fun x => hgC _)
  have hle : ∀ m : ℕ, ∫ x, g (B m x) ∂μ ≤ ∫ x, g x ∂μ := by
    intro m
    rw [← hint_avg m]
    refine integral_mono ?_ ?_ (hjensen m)
    · exact Integrable.of_bound (hg.comp (hBcont m)).aestronglyMeasurable C
        (Eventually.of_forall fun x => hgC _)
    · refine Integrable.const_mul ?_ _
      refine integrable_finsetSum _ fun k _ => ?_
      exact Integrable.of_bound (hg.comp (hf.iterate k)).aestronglyMeasurable C
        (Eventually.of_forall fun x => hgC _)
  -- dominated convergence
  have hlim : Tendsto (fun m => ∫ x, g (B m x) ∂μ) atTop (𝓝 (∫ _x, g p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hg.comp (hBcont m)).aestronglyMeasurable) (integrable_const C)
      (fun m => Eventually.of_forall fun x => hgC _) ?_
    filter_upwards [havg] with x hx
    have h1 : Tendsto (fun m => A m x) atTop (𝓝 (p : E)) := by
      have := (tendsto_add_atTop_iff_nat 1).mpr hx
      refine this.congr (fun m => ?_)
      simp [hA_def]
    have h2 : Tendsto (fun m => B m x) atTop (𝓝 p) := by
      rw [tendsto_subtype_rng]; exact h1
    exact (hg.tendsto p).comp h2
  have hconst : ∫ _x, g p ∂μ = g p := by simp
  rw [hconst] at hlim
  exact le_of_tendsto' hlim hle

end T42Aux

open T42Aux

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Set E} (hXc : IsCompact X) (hXconv : Convex ℝ X)
    (f : X → X) (hf : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving f μ μ) (p : X) (hp_fix : f p = p)
    (havg : ∀ᵐ x ∂μ, Tendsto
      (fun m : ℕ => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, ((f^[k] x : X) : E)) atTop (𝓝 (p : E))) :
    (∀ O : E → ℝ, ContinuousOn O X → ConvexOn ℝ X O → ConcaveOn ℝ X O →
        ∫ x, O x ∂μ = O p) ∧
    (∀ O : E → ℝ, ContinuousOn O X → ConvexOn ℝ X O → O p ≤ ∫ x, O x ∂μ) ∧
    (∀ O : E → ℝ, ContinuousOn O X → ConcaveOn ℝ X O → ∫ x, O x ∂μ ≤ O p) := by
  have hcv := fun O hO hc => convex_part hXc hXconv f hf μ hμ p havg O hO hc
  have hcc : ∀ O : E → ℝ, ContinuousOn O X → ConcaveOn ℝ X O → ∫ x, O x ∂μ ≤ O p := by
    intro O hO hc
    have h := hcv (fun z => -O z) hO.neg hc.neg
    have : ∫ x, -O (x : E) ∂μ = -∫ x, O x ∂μ := integral_neg _
    simp only [this] at h
    linarith
  exact ⟨fun O hO h1 h2 => le_antisymm (hcc O hO h2) (hcv O hO h1), hcv, hcc⟩
