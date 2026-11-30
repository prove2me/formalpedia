-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:17.017541+00:00
-- url     : https://prove2.me/submissions/1b7b8f4f-bce3-4ae6-ad01-521a73ff8b43

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal

/-- Transfer Chapter 6 path regularity to the published cadlag predicate,
including the vacuous left limit at the minimal time zero. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hregular : ∀ᵐ ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u ω) (Set.Ici t) t ∧
      (t = 0 ∨ ∃ x : E,
        Tendsto (fun u : NNReal => X u ω)
          (nhdsWithin t (Set.Iio t)) (nhds x))) :
    ∀ᵐ ω ∂P, ProbabilityTheory.IsCadlag (fun t : NNReal => X t ω) := by
  filter_upwards [hregular] with ω hω
  intro t
  rcases hω t with ⟨hright, hleft⟩
  refine ⟨hright, ?_⟩
  rcases hleft with ht | hlim
  · subst t
    refine ⟨X 0 ω, ?_⟩
    have hempty : (Set.Iio (0 : NNReal)) = ∅ := by
      ext u
      simp
    simp [hempty]
  · exact hlim
