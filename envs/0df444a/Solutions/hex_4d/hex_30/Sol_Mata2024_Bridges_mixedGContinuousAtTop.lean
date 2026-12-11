-- Prove2me | solution 1 for Mata2024.Bridges.mixedGContinuousAtTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:18.512822+00:00
-- url     : https://prove2.me/submissions/d8d4c495-3869-4d36-9c61-b76bc9c06355

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_9e.hex_c0.Thm_Mata2024_Bridges_mixedCostPayoffData
import Theorems.hex_3c.hex_50.Thm_Mata2024_Bridges_upperOccupationLeftAtTop
import Theorems.hex_43.hex_a8.Thm_Mata2024_Bridges_mixedGExterior
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hb : 0 < b)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1) :
    ContinuousAt (mixedG M α r β b p w) b := by
  let f (y : ℝ) := β*α-r*mixedSlope w p y
  obtain ⟨hm,_,hB⟩ := Mata2024.Bridges.mixedCostPayoffData α r β hr w hw p hp
  have H := Mata2024.Bridges.upperOccupationLeftAtTop M hM b α (β*α) hb hα
    (mul_nonneg hβ.le hα.le) f hm hB
  have hl : ContinuousWithinAt (mixedG M α r β b p w) (Iio b) b := by
    have H0 := H false
    have H1 := H true
    dsimp only [Bool.false_eq_true,if_false] at H0
    dsimp only [if_true] at H1
    exact continuousWithinAt_const.sub
      ((continuousWithinAt_const.mul H0).add (continuousWithinAt_const.mul H1))
  have hr' : ContinuousWithinAt (mixedG M α r β b p w) (Ici b) b := by
    have H := (Mata2024.Bridges.mixedGExterior M b α r β p hb.le w).2
    exact continuousWithinAt_const.congr (fun x hx => H x hx) rfl
  have h := hl.union hr'
  rwa [Iio_union_Ici,continuousWithinAt_univ] at h
