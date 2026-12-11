-- Prove2me | solution 1 for Mata2024.Bridges.rawShiftedLowerClockContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:40:22.134994+00:00
-- url     : https://prove2.me/submissions/b4d45d75-b852-46ed-b71c-fa04e99d47ba

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_bb.hex_3b.Thm_Mata2024_Bridges_baseLevyInteriorPassageContinuity
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Theorems.hex_14.hex_8b.Thm_Mata2024_Bridges_rawBelowShiftEquiv
import Theorems.hex_a2.hex_eb.Thm_Mata2024_Bridges_weakBelowEqStrictAtContinuity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂P,
      ContinuousAt (fun x => (strictBelow (fun t v => x+M.X t v) 0 ω : ℝ≥0∞)) b ∧
      weakBelow (fun t v => b+M.X t v) 0 ω = strictBelow (fun t v => b+M.X t v) 0 ω := by
  have H := Mata2024.Bridges.baseLevyInteriorPassageContinuity M hM (b+1) b
    ⟨hb,lt_add_of_pos_right _ zero_lt_one⟩
  filter_upwards [H] with ω ho
  have hZ : M.X 0 ω = 0 := congrFun M.levy.start_zero ω
  have HC : ContinuousAt (fun x => (strictBelow (fun t v => x+M.X t v) 0 ω : ℝ≥0∞)) b := by
    refine ho.2.congr ?_
    filter_upwards [Ioi_mem_nhds hb] with x hx
    exact (Mata2024.Bridges.rawStrictBelowIgnoresTimeZero M.X ω x 0 (by simpa [hZ] using hx.le)).symm
  have E (a : ℝ) : strictBelow (fun t v => b+M.X t v) a ω =
      strictBelow (fun t v => (b-a)+M.X t v) 0 ω := by
    rw [(Mata2024.Bridges.rawBelowShiftEquiv M.X ω b a).1,
      (Mata2024.Bridges.rawBelowShiftEquiv M.X ω (b-a) 0).1]
    congr 1
    ring
  have HC' : ContinuousAt (fun a => (strictBelow (fun t v => b+M.X t v) a ω : ℝ≥0∞)) 0 := by
    have hc : ContinuousAt (fun x => (strictBelow (fun t v => x+M.X t v) 0 ω : ℝ≥0∞)) (b-0) := by
      simpa only [sub_zero] using HC
    convert hc.comp (show ContinuousAt (fun a : ℝ => b-a) 0 from
      continuousAt_const.sub continuousAt_id) using 1
    funext a
    exact E a
  exact ⟨HC,Mata2024.Bridges.weakBelowEqStrictAtContinuity _ ω 0 HC'⟩
