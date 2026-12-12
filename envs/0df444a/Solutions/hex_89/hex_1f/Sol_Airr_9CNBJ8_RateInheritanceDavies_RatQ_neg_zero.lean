-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:33:48.186837+00:00
-- url     : https://prove2.me/submissions/7b6af182-ce90-494e-871f-a5417f518914

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution : -(0 : RatQ) = 0 := Quotient.sound (by show (-0 : Int) * 1 = 0 * 1; omega)
