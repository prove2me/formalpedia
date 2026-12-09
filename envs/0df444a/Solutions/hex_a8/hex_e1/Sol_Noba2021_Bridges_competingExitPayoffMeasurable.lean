-- Prove2me | solution 1 for Noba2021.Bridges.competingExitPayoffMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:05:27.022694+00:00
-- url     : https://prove2.me/submissions/429abb09-732a-44cb-a961-8ddf2f9de216

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : ℝ≥0 → Ω → ℝ) (l u q : ℝ)
    (hY : ∀ t, Measurable (Y t))
    (hc : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    (Measurable (fun ω => if firstAbove Y u ω < firstBelow Y l ω
      then disc q (firstAbove Y u ω) else 0)) ∧
    (Measurable (fun ω => if firstBelow Y l ω < firstAbove Y u ω
      then disc q (firstBelow Y l ω) else 0)) := by
  have ha : @Measurable Ω ℝ≥0∞ _ _ (fun ω => firstAbove Y u ω) := Noba2021.Bridges.strictPositivePassageMeasurable Y u hY hc
  have hbe (ω : Ω) : firstBelow Y l ω = firstAbove (fun t w => -Y t w) (-l) ω := by
    unfold firstBelow firstAbove
    simp only [neg_lt_neg_iff]
  have hb : @Measurable Ω ℝ≥0∞ _ _ (fun ω => firstBelow Y l ω) := by
    simp_rw [hbe]
    exact Noba2021.Bridges.strictPositivePassageMeasurable (fun t w => -Y t w) (-l)
      (fun t => (hY t).neg) (fun ω t => (hc ω t).neg)
  have he (t : ℝ≥0∞) : disc q t =
      if t = ⊤ then 0 else Real.exp (-q*t.toReal) := by
    rfl
  have hd : Measurable (fun t : ℝ≥0∞ => disc q t) := by
    simp_rw [he]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.continuous_exp.measurable.comp (measurable_const.mul ENNReal.measurable_toReal))
  refine ⟨Measurable.ite ?_ (hd.comp ha) measurable_const,
    Measurable.ite ?_ (hd.comp hb) measurable_const⟩
  · exact measurableSet_lt (α := ℝ≥0∞) ha hb
  · exact measurableSet_lt (α := ℝ≥0∞) hb ha
