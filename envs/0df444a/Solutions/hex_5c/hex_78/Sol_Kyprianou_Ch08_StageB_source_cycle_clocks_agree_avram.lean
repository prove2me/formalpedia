-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_cycle_clocks_agree_avram
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:23:24.5881+00:00
-- url     : https://prove2.me/submissions/db5204cd-c960-40df-9048-0e9930d97962

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b) (w : Ω) :
    @Eq ℝ≥0∞ (tauPlus (shifted A.X r) b w)
      (AvramDividend.Classical.twoSidedExitUpTime A (b - r) w) ∧
    @Eq ℝ≥0∞ (tauMinus (shifted A.X r) 0 w)
      (AvramDividend.Classical.twoSidedExitDownTime A (-r) w) := by
  constructor
  · unfold tauPlus AvramDividend.Classical.twoSidedExitUpTime
    apply le_antisymm
    · refine le_iInf₂ fun t ht => sInf_le ?_
      have h : 0 < t := by
        by_contra! h
        rw [le_antisymm h zero_le, A.X_zero] at ht
        linarith
      refine ⟨t, h, rfl, ?_⟩
      unfold shifted
      linarith
    · refine le_sInf ?_
      rintro _ ⟨t, _, rfl, ht⟩
      unfold shifted at ht
      exact iInf₂_le t (by linarith)
  · unfold tauMinus AvramDividend.Classical.twoSidedExitDownTime
    apply le_antisymm
    · refine le_iInf₂ fun t ht => sInf_le ?_
      have h : 0 < t := by
        by_contra! h
        rw [le_antisymm h zero_le, A.X_zero] at ht
        linarith
      refine ⟨t, h, rfl, ?_⟩
      unfold shifted
      linarith
    · refine le_sInf ?_
      rintro _ ⟨t, _, rfl, ht⟩
      unfold shifted at ht
      exact iInf₂_le t (by linarith)
