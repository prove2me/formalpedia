-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.extended_exponential_law_determined_by_strict_tails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:51:20.544725+00:00
-- url     : https://prove2.me/submissions/918cdc86-7bd1-42a0-8388-543f5fc87ef0

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (P Q : Measure Mass) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (q : Time) (hP : Killing.HasExponentialKilling P id q)
    (hQ : Killing.HasExponentialKilling Q id q) : P = Q := by
  have H (b : Mass) : P (Ioi b) = Q (Ioi b) := by
    by_cases h : b = ⊤
    · simp [h]
    · have hB := ENNReal.coe_toNNReal h
      rw [← hB]
      exact (hP b.toNNReal).trans (hQ b.toNNReal).symm
  apply Measure.ext_of_Iic
  intro b
  rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,measure_univ,H]
