-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.bounded_supremum_supported_by_initial_mass
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:17.57704+00:00
-- url     : https://prove2.me/submissions/0a849d54-ad60-48ea-8ae5-a3cc721cbcbe

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup)
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round13

/-- The whole-path supremum dominates the initial population. -/
theorem populationSup_ge_initial {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (ω : Ω) :
    Y.process 0 ω ≤ populationSup Y ω := by
  refine le_csSup ⟨(⊤ : Mass), fun _ _ => le_top⟩ ?_
  show Y.process 0 ω ∈ Set.range (fun t : Time => Y.process t ω)
  exact ⟨0, rfl⟩

end Kyprianou.Ch10.Round13

/-- The bounded-supremum event of Corollary 10.8 is carried by the initial
mass: a path that starts at x cannot have its whole-path supremum below x, and
the bounded-supremum event is dominated by the initial-mass sublevel event.
So the hypothesis x ≤ a of the corollary is forced by the model, not an
artifact of the formulation. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (x a : Kyprianou.Ch10.Time), a < x →
      ((∀ ω : Ω, Y.process 0 ω = (x : Kyprianou.Ch10.Mass) →
          ¬ (Kyprianou.Ch10.StageD.populationSup Y ω ≤ (a : Kyprianou.Ch10.Mass))) ∧
       (Y.law x) {ω | Kyprianou.Ch10.StageD.populationSup Y ω ≤ (a : Kyprianou.Ch10.Mass)}
          ≤ (Y.law x) {ω | Y.process 0 ω ≤ (a : Kyprianou.Ch10.Mass)}) := by
  intro Ω _ Y x a hax
  constructor
  · intro ω hω hsup
    have h1 : (x : Kyprianou.Ch10.Mass) ≤ Kyprianou.Ch10.StageD.populationSup Y ω := by
      rw [← hω]
      exact Kyprianou.Ch10.Round13.populationSup_ge_initial Y ω
    have h2 : (x : Kyprianou.Ch10.Mass) ≤ (a : Kyprianou.Ch10.Mass) := le_trans h1 hsup
    exact absurd (ENNReal.coe_le_coe.mp h2) (not_le_of_gt hax)
  · exact measure_mono (fun ω hω =>
      le_trans (Kyprianou.Ch10.Round13.populationSup_ge_initial Y ω) hω)
