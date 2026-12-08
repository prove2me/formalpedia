-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_window_mass_from_laplace_moments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:13:19.153401+00:00
-- url     : https://prove2.me/submissions/223d9ad3-593e-4c05-96dc-335253a77d5f

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.UnitInterval
import Theorems.hex_0c.hex_53.Thm_LoeffenRenaud2010_Bridges_unit_interval_weak_convergence_of_moments
import Theorems.hex_d1.hex_f9.Thm_LoeffenRenaud2010_Bridges_finite_measure_null_frontier_limit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval
set_option autoImplicit false

theorem solution (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hμ : (μ : Measure ℝ) univ ≠ 0)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), 0 ≤ x)
    (hm : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (hAtom : ∀ x > (0 : ℝ), (μ : Measure ℝ) {x} = 0)
    (hLap : ∀ k : ℕ,
      Tendsto (fun n => ∫ x, Real.exp (-((k : ℝ)*x)) ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, Real.exp (-((k : ℝ)*x)) ∂(μ : Measure ℝ)))) :
    ∀ a b, 0 < a → a < b → Tendsto (fun n => (μs n : Measure ℝ).real (Icc a b))
      atTop (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  let f : ℝ → I := fun x => ⟨Real.exp (-max x 0), (Real.exp_nonneg _),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  have hfC : Continuous f :=
    (Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)).subtype_mk _
  have hf := hfC.measurable
  have hM (ν : FiniteMeasure ℝ) (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) (k : ℕ) :
      (∫ x : I, (x : ℝ)^k ∂(ν.map f : Measure I)) =
      ∫ x, Real.exp (-((k : ℝ)*x)) ∂(ν : Measure ℝ) := by
    change (∫ x : I, (x : ℝ)^k ∂((ν : Measure ℝ).map f)) = _
    have ht : Continuous (fun x : I => (x : ℝ)^k) := continuous_subtype_val.pow _
    rw [integral_map hf.aemeasurable ht.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hν] with x hx
    dsimp [f]
    rw [max_eq_left hx, ← Real.exp_nat_mul]
    congr 1
    ring
  have hc : Tendsto (fun n => (μs n).map f) atTop (𝓝 (μ.map f)) := by
    apply LoeffenRenaud2010.Bridges.unit_interval_weak_convergence_of_moments
    intro k
    simp_rw [hM _ (hs _) k]
    rw [hM μ hm k]
    exact hLap k
  have hN : μ.map f ≠ 0 := by
    intro he
    have H := μ.map_apply' hf.aemeasurable (A := univ) MeasurableSet.univ
    rw [he,preimage_univ] at H
    exact hμ (by simpa using H.symm)
  intro a b ha hab
  let D := Icc (Real.exp (-b)) (Real.exp (-a))
  let E : Set I := (fun x => (x : ℝ)) ⁻¹' D
  have hEm : MeasurableSet E := measurable_subtype_coe measurableSet_Icc
  have hmax (x t : ℝ) (ht : 0 < t) (hx : max x 0 = t) : x = t := by
    by_cases h : 0 ≤ x
    · simpa only [max_eq_left h] using hx
    · rw [max_eq_right (le_of_not_ge h)] at hx
      exact False.elim (ht.ne' hx.symm)
  have he : f ⁻¹' E = Icc a b := by
    ext x
    change (Real.exp (-b) ≤ Real.exp (-max x 0) ∧ Real.exp (-max x 0) ≤ Real.exp (-a)) ↔ x ∈ Icc a b
    simp only [Real.exp_le_exp,neg_le_neg_iff,mem_Icc]
    constructor
    · intro h
      have hx : 0 ≤ x := by
        by_contra! hneg
        rw [max_eq_right hneg.le] at h
        linarith [h.2]
      simpa only [max_eq_left hx, and_comm] using h
    · intro h
      rw [max_eq_left (ha.le.trans h.1)]
      exact ⟨h.2,h.1⟩
  have hD : frontier D = {Real.exp (-b),Real.exp (-a)} :=
    frontier_Icc (Real.exp_le_exp.mpr (by linarith))
  have hFront : f ⁻¹' frontier E ⊆ ({a,b} : Set ℝ) := by
    intro x hx
    have hxE := continuous_subtype_val.frontier_preimage_subset D
      (show f x ∈ frontier E from hx)
    change Real.exp (-max x 0) ∈ frontier D at hxE
    rw [hD,mem_insert_iff,mem_singleton_iff] at hxE
    rcases hxE with hb'|ha'
    · have h' := neg_injective (Real.exp_injective hb')
      exact Or.inr (hmax _ _ (ha.trans hab) h')
    · have h' := neg_injective (Real.exp_injective ha')
      exact Or.inl (hmax _ _ ha h')
  have hf0 : (μ.map f : Measure I) (frontier E) = 0 := by
    rw [μ.map_apply' hf.aemeasurable isClosed_frontier.measurableSet]
    exact measure_mono_null hFront (measure_union_null (hAtom a ha) (hAtom b (ha.trans hab)))
  have ht := LoeffenRenaud2010.Bridges.finite_measure_null_frontier_limit
    (fun n => (μs n).map f) (μ.map f) hN hc E hf0
  simpa only [measureReal_def, FiniteMeasure.map_apply' _ hf.aemeasurable hEm,he] using ht
