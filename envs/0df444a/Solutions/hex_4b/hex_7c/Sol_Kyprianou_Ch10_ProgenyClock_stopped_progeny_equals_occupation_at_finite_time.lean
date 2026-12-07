-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.stopped_progeny_equals_occupation_at_finite_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:49:08.108854+00:00
-- url     : https://prove2.me/submissions/2b873d13-83cd-43da-9a8e-3f8431e2272c

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (t : Time) :
    stoppedProgenyV3 Y w (t : Mass) = Clock.occupation Y.process w t := by
  rw [stoppedProgenyV3,if_neg ENNReal.coe_ne_top,Clock.occupation,ENNReal.coe_toReal]
  congr 1
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

