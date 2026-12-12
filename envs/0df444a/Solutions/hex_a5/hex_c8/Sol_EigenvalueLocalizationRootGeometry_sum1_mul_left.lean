-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:04:50.700497+00:00
-- url     : https://prove2.me/submissions/3ac14038-41b8-458c-8e48-d69cee4f48fe

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open EigenvalueLocalizationRootGeometry

theorem solution (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n := by
  intro n
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1]; rw [mul_add, ih]
