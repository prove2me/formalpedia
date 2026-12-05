-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.probabilityClockOccupationMeasurePrePostSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:54.937466+00:00
-- url     : https://prove2.me/submissions/578b158d-7867-49e4-a5c0-c703f4a6c2f5

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y)) (C : Set E)
    (hC : MeasurableSet C)
    (hSupp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Y t ω ∈ C) :
    ∃ U : Measure E, U Set.univ ≤ 1 ∧ U Cᶜ = 0 ∧
      ∀ A : Set E, MeasurableSet A →
        U A = (∫⁻ t, P {ω | (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ A} ∂ν) ∧
        (∫⁻ t, P {ω | Y t ω ∈ A} ∂ν) =
          U A + ∫⁻ t, P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} ∂ν := by
  let Yp : ℝ≥0 × Ω → E := Function.uncurry Y
  let J : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) < τ p.2}
  have hJ : MeasurableSet J :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)
  let μ := ν.prod P
  let U := (μ.restrict J).map Yp
  have hVal (A : Set E) (hA : MeasurableSet A) :
      U A = ∫⁻ t, P {ω | (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ A} ∂ν := by
    change ((μ.restrict J).map Yp) A = _
    rw [Measure.map_apply hY hA, Measure.restrict_apply (hY hA), inter_comm]
    rw [Measure.prod_apply (hJ.inter (hY hA))]
    rfl
  refine ⟨U, ?_, ?_, ?_⟩
  · change ((μ.restrict J).map Yp) Set.univ ≤ 1
    rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := μ))
  · rw [hVal Cᶜ hC.compl]
    have he : (fun t : ℝ≥0 => P {ω | (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ Cᶜ}) =
        fun _ => 0 := by
      funext t
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hSupp] with ω hω
      change ((t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ Cᶜ) = False
      exact propext ⟨fun h => h.2 (hω t h.1), False.elim⟩
    rw [he]
    exact lintegral_zero
  · intro A hA
    refine ⟨hVal A hA, ?_⟩
    let B := Yp ⁻¹' A
    have hB : MeasurableSet B := hY hA
    have hEq : μ B = (μ.restrict J) B + (μ.restrict Jᶜ) B := by
      rw [← Measure.add_apply, Measure.restrict_add_restrict_compl hJ]
    have hμ : μ B = ∫⁻ t, P {ω | Y t ω ∈ A} ∂ν :=
      Measure.prod_apply hB
    have hR : (μ.restrict Jᶜ) B =
        ∫⁻ t, P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} ∂ν := by
      rw [Measure.restrict_apply hB, inter_comm, Measure.prod_apply (hJ.compl.inter hB)]
      apply lintegral_congr
      intro t
      congr 1
      ext ω
      change (¬ (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ A) ↔
        (τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A)
      exact and_congr not_lt Iff.rfl
    rw [← hμ, hEq, hR, Measure.map_apply hY hA]
