-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectedOccupationTimeSectionsMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:20:33.279461+00:00
-- url     : https://prove2.me/submissions/1a8663ad-9ac3-4ec5-9b26-3005dafe851d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Mathlib.MeasureTheory.Measure.Prod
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
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (fun t : ℝ≥0 =>
      P {ω | (t : WithTop ℝ≥0) < reflectedInfExit X x a ω ∧ reflectAtInf X x t ω ∈ B}) := by
  classical
  obtain ⟨Y, _, hYm, hYc, hYX⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P X hX
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨R, hRm, hR⟩ := borelInfimumReflectedStateFromDenseSamplesV1 d hd x hx
  let S : Set ℝ≥0 := Set.range d
  haveI : Countable S := (Set.countable_range d).to_subtype
  obtain ⟨hTm, hT⟩ := reflectedInfStrictClockCountablePairsV1 S hd x a ha
  let H (t : ℝ≥0) (ω : Ω) := R (t, fun k => Y (d k) ω)
  have hH : Measurable (Function.uncurry H) :=
    hRm.comp (measurable_fst.prodMk
        ((measurable_pi_lambda _ fun k => hYm (d k)).comp measurable_snd))
  let C : Ω → WithTop ℝ≥0 := fun ω =>
    ⨅ v : S, if 0 < v.1 ∧ (a < Y v.1 ω + x ∨ ∃ u : S, u.1 < v.1 ∧ a < Y v.1 ω - Y u.1 ω)
      then (v.1 : WithTop ℝ≥0) else ⊤
  have hC : Measurable C :=
    hTm.comp (measurable_pi_lambda _ fun s : S => hYm s.1)
  let J : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) < C p.2 ∧ H p.1 p.2 ∈ B}
  have hJ : MeasurableSet J :=
    (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
      (hC.comp measurable_snd)).inter (hH hB)
  have hM : Measurable (fun t => P (Prod.mk t ⁻¹' J)) :=
    measurable_measure_prodMk_left hJ
  convert hM using 1
  funext t
  apply measure_congr
  filter_upwards [hYX] with ω hω
  have hrc := fun s => (hYc ω s).1
  have hb := occupationCadlagBoundBelow (fun s => Y s ω) (hYc ω)
  have hcx : C ω = reflectedInfExit X x a ω := by
    calc
      C ω = reflectedInfExit (fun s (_ : Unit) => Y s ω) x a () := (hT _ hrc hb).symm
      _ = reflectedInfExit X x a ω := by
        unfold reflectedInfExit tauPlus
        congr 1
        ext z
        simp only [mem_ofPred_eq, reflectAtInf, runningInf, hω]
  have hhx : H t ω = reflectAtInf X x t ω := by
    calc
      H t ω = reflectAtInf (fun s (_ : Unit) => Y s ω) x t () := hR (fun s => Y s ω) hrc hb t
      _ = reflectAtInf X x t ω := by simp only [reflectAtInf, runningInf, hω]
  change ((t : WithTop ℝ≥0) < reflectedInfExit X x a ω ∧ reflectAtInf X x t ω ∈ B) =
    ((t : WithTop ℝ≥0) < C ω ∧ H t ω ∈ B)
  rw [hcx, hhx]
