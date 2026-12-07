-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reflected_scale_companion_agrees_with_branching_scale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:22:17.139509+00:00
-- url     : https://prove2.me/submissions/e807f141-7771-4482-9cd0-4b29676c4a28

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (scaleZ)
set_option autoImplicit false

theorem solution
    (q x : Time) (V : ℝ → ℝ) (W : Time → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → V t = W t.toNNReal) :
    Zscale (q : ℝ) V (x : ℝ) = scaleZ q W x := by
  unfold Zscale scaleZ
  rw [intervalIntegral.integral_of_le x.coe_nonneg]
  have hSet : (volume : Measure ℝ).restrict (Ioc 0 (x : ℝ)) = volume.restrict (Icc 0 (x : ℝ)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hSet]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) (x:ℝ)))] with t ht
  exact h t ht.1

