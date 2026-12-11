-- Prove2me | solution 1 for CoadjointFlagSync.euclidean_universal_negative_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:52:54.242399+00:00
-- url     : https://prove2.me/submissions/42431269-4c99-43fb-9cf4-80f514ebd613

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 : Int) (hD1 : 0 < D1) (hD2 : 0 < D2) :
    let p := D1 * D1
    let q := 4 * D2 * (D1 + D2)
    2 * D2 * (D1 + D2) * p - D1 * D1 * q = -2 * (D1 * D1) * (D2 * (D1 + D2))
      ∧ 2 * D2 * (D1 + D2) * p - D1 * D1 * q < 0 := by
  intro p q
  have h : 0 < (D1 * D1) * (D2 * (D1 + D2)) := by positivity
  constructor
  · simp only [p, q]; ring
  · simp only [p, q]; nlinarith
