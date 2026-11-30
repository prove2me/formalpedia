-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.le_mul_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:28:49.688922+00:00
-- url     : https://prove2.me/submissions/cdf38462-5082-4f60-9385-605567036fd0

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {a z t : ℝ} (ha : 0 ≤ a) (hz : 1 ≤ z) (ht : a * z = t) : a ≤ t := by
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ a * z := mul_le_mul_of_nonneg_left hz ha
    _ = t := ht
