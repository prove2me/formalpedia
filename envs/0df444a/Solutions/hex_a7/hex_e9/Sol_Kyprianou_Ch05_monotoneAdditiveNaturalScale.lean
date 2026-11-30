-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneAdditiveNaturalScale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:11:02.136248+00:00
-- url     : https://prove2.me/submissions/c6902e17-63e1-4f7f-bad4-86dd4861ddc5

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ENNReal.Real

open Set
open scoped NNReal
open scoped ENNReal

set_option autoImplicit false

theorem solution (f : NNReal → Real) (hadd : ∀ s t, f (s+t) = f s + f t)
    (hm : Monotone f) :
    ∀ (n : Nat) (t : NNReal), f (n • t) = (n : Real) * f t := by
  intro n t
  have h0 : f 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    linarith
  induction n with
  | zero =>
    simp [h0]
  | succ n ih =>
    rw [succ_nsmul, hadd, ih]
    push_cast
    ring
