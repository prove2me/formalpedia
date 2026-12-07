-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.leftLimit_field
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:17:31.825061+00:00
-- url     : https://prove2.me/submissions/fb76a983-021b-4dbc-8d1e-2977b0fcedd9

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω)) :
    ∃ L : ℝ≥0 → Ω → ℝ,
      ∀ (ω : Ω) (t : ℝ≥0), 0 < t →
        Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)) := by
  have key : ∀ (ω : Ω) (t : ℝ≥0), ∃ l : ℝ,
      Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds l) := by
    intro ω t
    by_cases ht : 0 < t
    · exact (hY ω t).2
    · refine ⟨0, ?_⟩
      have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
      subst ht0
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' : x < (0 : ℝ≥0) := hx
        exact absurd hx' (not_lt_of_ge zero_le)
      rw [hempty, nhdsWithin_empty]
      exact tendsto_bot
  exact ⟨fun t ω => Classical.choose (key ω t),
    fun ω t _ => Classical.choose_spec (key ω t)⟩
