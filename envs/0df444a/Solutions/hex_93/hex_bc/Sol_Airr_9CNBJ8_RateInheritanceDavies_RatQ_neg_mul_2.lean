-- Prove2me | solution 2 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:35:07.02785+00:00
-- url     : https://prove2.me/submissions/934e7fec-6a67-4d03-9c4b-9e7afda18cdc

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  apply Quotient.sound
  show rawEquiv _ _
  simp [rawEquiv, rawMul, rawNeg, Int.neg_mul]
