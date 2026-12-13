-- Prove2me | solution 1 for Kyprianou.Ch02.bvLevyIsLevyProcessSubLinearV1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:11:36.282436+00:00
-- url     : https://prove2.me/submissions/71c14205-9abe-4e6c-a536-6c8282b1f493

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) (hY : ProbabilityTheory.IsLevyProcess Y P) (c : ℝ) :
    ProbabilityTheory.IsLevyProcess (fun t ω => Y t ω - c * (t : ℝ)) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ω
    have := congrFun hY.start_zero ω
    simp [this]
  · intro n t ht
    have h := (hY.indep_increments n t ht).comp
      (fun k : Fin n => fun x : ℝ => x - c * ((t k.succ : ℝ) - (t k.castSucc : ℝ)))
      (fun k => by fun_prop)
    convert h using 1
    funext k ω
    simp only [increment, Function.comp]
    ring
  · intro s h
    have h1 := (hY.stationary_increments s h).comp
      (u := fun x : ℝ => x - c * (h : ℝ)) (by fun_prop)
    convert h1 using 1
    · funext ω
      simp only [increment, Function.comp, NNReal.coe_add]
      ring
    · funext ω
      simp only [increment, Function.comp, NNReal.coe_zero]
      ring
  · filter_upwards [hY.cadlag_ae] with ω hω
    intro t
    obtain ⟨h1, l, h2⟩ := hω t
    have hc : Continuous (fun t : ℝ≥0 => c * (t : ℝ)) := by fun_prop
    refine ⟨h1.sub hc.continuousWithinAt, l - c * (t : ℝ), ?_⟩
    exact h2.sub (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
