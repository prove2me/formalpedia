-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceJointMeasurableInfimumReflectionVersionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:40.520116+00:00
-- url     : https://prove2.me/submissions/83802593-065f-4f06-9bd2-d03c5c2963c9

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem occupationCadlagBoundBelow (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨B, hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-B, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  have hb : -f s ≤ B := hB ⟨s, hs, rfl⟩
  linarith only [hb]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (x : ℝ) (hx : 0 ≤ x) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = reflectAtInf X x t ω := by
  obtain ⟨Xc, _, hMc, hCc, hEq⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P X hX
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨R,hR,hEval⟩ := borelInfimumReflectedStateFromDenseSamplesV1 d
    (TopologicalSpace.denseRange_denseSeq _) x hx
  let Y (t : ℝ≥0) (ω : Ω) := R (t, fun k => Xc (d k) ω)
  have hY : Measurable (Function.uncurry Y) :=
    hR.comp (measurable_fst.prodMk
      ((measurable_pi_lambda _ fun k => hMc (d k)).comp measurable_snd))
  refine ⟨Y,hY,?_⟩
  filter_upwards [hEq] with ω hω
  intro t
  calc
    Y t ω = reflectAtInf (fun s (_ : Unit) => Xc s ω) x t () :=
      hEval _ (fun s => (hCc ω s).1)
        (occupationCadlagBoundBelow (fun s => Xc s ω) (hCc ω)) t
    _ = reflectAtInf X x t ω := by simp only [reflectAtInf, runningInf, hω]
