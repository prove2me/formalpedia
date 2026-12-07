-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.path_law_from_positive_prefixes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:21.533638+00:00
-- url     : https://prove2.me/submissions/c9560fa9-9695-42eb-aeca-98adb36e0d42

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {V : Type*} [MeasurableSpace V]
    (P Q : Measure (ℝ≥0 → V)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (t : ℝ≥0), 0 < t →
      P.map (fun p (s : {s : ℝ≥0 // s ≤ t}) => p s.1) =
      Q.map (fun p (s : {s : ℝ≥0 // s ≤ t}) => p s.1)) :
    P = Q := by
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => V))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
  let t := I.sup id + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let R (p : ℝ≥0 → V) (s : {s : ℝ≥0 // s ≤ t}) := p s.1
  have hi (i : {i // i ∈ I}) : i.1 ≤ t := by
    have h₀ : i.1 ≤ I.sup id := Finset.le_sup (f := id) i.2
    exact h₀.trans (le_add_of_nonneg_right zero_le_one)
  let F (p : {s : ℝ≥0 // s ≤ t} → V) (i : {i // i ∈ I}) :=
    p ⟨i.1,hi i⟩
  have hR : Measurable R := measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hEq : cylinder I B = R ⁻¹' (F ⁻¹' B) := rfl
  rw [hEq, ← Measure.map_apply hR (hF hB), ← Measure.map_apply hR (hF hB), h t ht]
