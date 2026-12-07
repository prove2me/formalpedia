-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.hasLevyLaw_mk
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:34:27.104924+00:00
-- url     : https://prove2.me/submissions/37c9f6b8-a3f5-4576-895d-1ee83e12916a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
import Theorems.hex_f9.hex_9e.Thm_Kyprianou_Ch10_Levy_stationary_increments
import Theorems.hex_cd.hex_fa.Thm_Kyprianou_Ch10_Levy_indep_past_increment

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω₀ → ℝ}
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω)
    (hYcadlag : ∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω))
    {Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ)}
    (hpath : Xp.path = fun t p => p.2 + Y t p.1)
    (hlaw : Xp.law = fun x => P.map fun ω => (ω, x)) :
    Kyprianou.Ch10.Levy.HasLevyLaw Xp := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω t
    rw [hpath]
    exact tendsto_const_nhds.add (hYcadlag ω.1 t).1
  · intro x s t
    rw [hlaw, hpath]
    exact Kyprianou.Ch10.Levy.stationary_increments hX hXmeas hYmeas hYae x s t
  · intro x s t
    rw [hlaw, hpath]
    exact Kyprianou.Ch10.Levy.indep_past_increment hX hXmeas hYmeas hYae x s t
