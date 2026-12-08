-- Prove2me | solution 1 for Kyprianou.Ch10.Round28.tilt_bridge
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T19:48:12.433053+00:00
-- url     : https://prove2.me/submissions/a833a73f-fa73-4327-abd1-352b1eb66bf9

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_2a.hex_42.Thm_Kyprianou_Ch10_Round27_conditioned_law_cadlag_under_density_tilt
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x t : Time) (C : Conditioning.CandidateLaw Ω),
        0 < t →
        (C.tilted = (Y.law x).withDensity (populationDensity Y ρ x t) →
          (∀ A : Set Ω, MeasurableSet A →
             C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (HasCadlagPaths Y →
            ∀ᵐ ω ∂ C.tilted, ∀ s : Time,
              ContinuousWithinAt (fun u => Y.process u ω) (Ici s) s)) ∧
        ((∀ A : Set Ω, MeasurableSet A → @MeasurableSet Ω (C.filtration t) A) →
          (∀ A : Set Ω, @MeasurableSet Ω (C.filtration t) A →
             C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
          ∀ A : Set Ω, MeasurableSet A →
            C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) := by
  intro Ω m Y ρ x t C ht
  refine ⟨?_, ?_⟩
  · intro hRN
    refine ⟨?_, ?_⟩
    · intro A hA
      rw [hRN]
      exact withDensity_apply (populationDensity Y ρ x t) hA
    · intro hCad
      have hstrong : ∀ (A : Set Ω), MeasurableSet A →
          C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x := by
        intro A hA
        rw [hRN]
        exact withDensity_apply (populationDensity Y ρ x t) hA
      exact Kyprianou.Ch10.Round27.conditioned_law_cadlag_under_density_tilt
        Ω m Y ρ x t C ht hstrong hCad
  · intro hfull hweak
    intro A hA
    exact hweak A (hfull A hA)
