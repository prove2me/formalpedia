-- Prove2me | solution 1 for Kyprianou.Ch03.germ_events_are_nullMeasurable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:18:31.697158+00:00
-- url     : https://prove2.me/submissions/1a2472c2-cc53-4f70-a2c0-2b823d33c17f

import Mathlib
import Definitions.hex_e2.hex_59.Def_DurrettProbability_Brownian
open MeasureTheory ProbabilityTheory DurrettProbability Set
open scoped NNReal
set_option autoImplicit false

theorem solution : ¬ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    {A : Set Omega}
    (hA : @MeasurableSet Omega (germSigma Y) A),
    NullMeasurableSet A P) := by
  intro h
  letI : MeasurableSpace Bool := ⊥
  let Y : NNReal → Bool → Real := fun _ ω => if ω then 1 else 0
  have hA : @MeasurableSet Bool (germSigma Y) {true} := by
    unfold germSigma
    rw [MeasurableSpace.measurableSet_iInf]
    intro t
    rw [MeasurableSpace.measurableSet_iInf]
    intro _
    unfold pastSigma
    have h0 : (0 : NNReal) ∈ Set.Iic t := Set.mem_Iic.mpr (zero_le (a := t))
    refine (le_iSup₂ (f := fun s (_ : s ∈ Set.Iic t) =>
      MeasurableSpace.comap (Y s) (inferInstance : MeasurableSpace ℝ)) 0 h0) _ ?_
    refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    ext ω; cases ω <;> simp [Y]
  have hN := h (Measure.dirac true) Y hA
  obtain ⟨t, hts, htm, hae⟩ := hN.exists_measurable_subset_ae_eq
  rcases MeasurableSpace.measurableSet_bot_iff.mp htm with rfl | rfl
  · have h1 : (Measure.dirac true : Measure Bool) {true} = 1 :=
      Measure.dirac_apply_of_mem rfl
    have h2 := measure_congr hae
    rw [measure_empty, h1] at h2
    exact zero_ne_one h2
  · exact absurd (hts (mem_univ false)) (by simp)
