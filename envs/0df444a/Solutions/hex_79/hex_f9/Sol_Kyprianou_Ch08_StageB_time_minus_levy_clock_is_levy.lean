-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.time_minus_levy_clock_is_levy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:36.762846+00:00
-- url     : https://prove2.me/submissions/6ce78c0f-e8f3-4a0c-832e-546d6a2733de

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

/-- The time-minus-clock process is Lévy whenever the real clock is
Lévy. Each transformed increment is an affine map of one old increment. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    IsLevyProcess (fun t : ℝ≥0 => fun w => (t : ℝ) - X t w) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t w => (t : ℝ) - X t w
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext w
    change (↑(0 : ℝ≥0) : ℝ) - X 0 w = 0
    simp [hX.start_zero]
  · intro n ts hts
    have h := (hX.indep_increments n ts hts).comp (fun (i : Fin n) (x : ℝ) =>
      ((ts i.succ : ℝ) - (ts i.castSucc : ℝ)) - x) (fun i => by fun_prop)
    convert h using 1
    ext i w
    simp only [Y, Function.comp_apply, increment]
    ring
  · intro s t
    have h := (hX.stationary_increments s t).comp (u := fun x : ℝ => (t : ℝ) - x)
      (by fun_prop)
    convert h using 1 <;> (ext w; simp only [Y, increment, NNReal.coe_add, NNReal.coe_zero,
      Function.comp_apply]; ring)
  · filter_upwards [hX.cadlag_ae] with w hw
    intro t
    obtain ⟨hr, l, hl⟩ := hw t
    exact ⟨NNReal.continuous_coe.continuousWithinAt.sub hr, (t : ℝ) - l,
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hl⟩
