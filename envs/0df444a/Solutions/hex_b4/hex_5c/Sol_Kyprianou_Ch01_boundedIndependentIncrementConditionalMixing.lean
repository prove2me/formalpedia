-- Prove2me | solution 1 for Kyprianou.Ch01.boundedIndependentIncrementConditionalMixing
-- status  : ACCEPTED   (disprove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:55:53.420756+00:00
-- url     : https://prove2.me/submissions/b7bcee37-cfee-4f82-a5d5-a164fe293cb4

import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Normed.Module.Basic

open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

set_option linter.unusedVariables false in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ (inferInstance : MeasurableSpace Ω))
    (Y Z : Ω → ℝ)
    (f : ℝ → ℝ) (K : ℝ)
    (hYm : @Measurable Ω ℝ m (inferInstance : MeasurableSpace ℝ) Y)
    (hZm : Measurable Z)
    (hf : Measurable f)
    (hBound : ∀ y, ‖f y‖ ≤ K)
    (hIndep : Indep (MeasurableSpace.comap Z (inferInstance : MeasurableSpace ℝ)) m P),
    P[(fun ω => f (Y ω + Z ω)) | m] =ᵐ[P]
      (fun ω => ∫ ξ, f (Y ω + Z ξ) ∂P)) := by
  intro h
  let Ω := Bool
  let a : Ω := true
  let b : Ω := false
  let : MeasurableSpace Ω := ⊥
  let P : Measure Ω := Measure.dirac a
  let : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hnot : ¬ (⊤ : MeasurableSpace Ω) ≤ ⊥ := by
    intro hle
    have hs := hle ({a} : Set Ω) (by trivial)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hEmpty | hUniv
    · have ha : a ∈ ({a} : Set Ω) := by simp
      rw [hEmpty] at ha
      exact ha
    · have hb : b ∈ ({a} : Set Ω) := by
        rw [hUniv]
        trivial
      exact Bool.false_ne_true (Set.mem_singleton_iff.mp hb)
  have hind : Indep (MeasurableSpace.comap (fun _ : Ω => (0 : ℝ))
      (inferInstance : MeasurableSpace ℝ)) ⊤ P := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  -- In the published statement the inferred measurable space in `hm` is `m`.
  have heq := @h Ω ⊥ P inferInstance ⊤ le_rfl (fun _ => 0) (fun _ => 0)
    (fun _ => 1) 1 measurable_const measurable_const measurable_const (by simp) hind
  rw [condExp_of_not_le hnot] at heq
  obtain ⟨ω, hω⟩ := heq.exists
  simp at hω
