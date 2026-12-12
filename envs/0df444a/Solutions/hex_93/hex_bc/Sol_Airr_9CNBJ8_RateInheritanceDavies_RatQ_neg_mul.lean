-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:34:38.006181+00:00
-- url     : https://prove2.me/submissions/f6f7879f-38eb-448c-92d7-6fd9f53b268a

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x y : RatQ) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
    rw [Int.neg_mul])
