-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lastExitShifted_le_iff_futureNonnegativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:04:40.338612+00:00
-- url     : https://prove2.me/submissions/6a6a680f-0e75-4a69-af45-3dd2c2fa4120

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (y : ℝ) (w : Ω) (t : ℝ≥0) :
    lastExitShifted X y w ≤ (t : WithTop ℝ≥0) ↔
      ∀ s : ℝ≥0, 0 < s → 0 ≤ y + X (t+s) w := by
  constructor
  · intro h s hs
    by_contra hn
    have ht : t < t+s := lt_add_of_pos_right t hs
    have hMem : ((t+s : ℝ≥0) : WithTop ℝ≥0) ∈
        {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = v ∧ shifted X y u w < 0} :=
      ⟨t+s, (zero_le : 0 ≤ t).trans_lt ht, rfl, lt_of_not_ge hn⟩
    have hle : ((t+s : ℝ≥0) : WithTop ℝ≥0) ≤ lastExitShifted X y w :=
      le_sSup hMem
    exact (not_lt_of_ge (WithTop.coe_le_coe.mp (hle.trans h))) ht
  · intro h
    apply sSup_le
    rintro _ ⟨u,hu,rfl,hn⟩
    apply WithTop.coe_le_coe.mpr
    by_contra hbad
    have ht : t < u := lt_of_not_ge hbad
    have hu' := h (u-t) (tsub_pos_iff_lt.mpr ht)
    rw [add_tsub_cancel_of_le ht.le] at hu'
    exact (not_lt_of_ge hu') hn
