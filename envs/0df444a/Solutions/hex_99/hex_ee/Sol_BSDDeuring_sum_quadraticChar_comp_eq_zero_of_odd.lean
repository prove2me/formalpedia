-- Prove2me | solution 1 for BSDDeuring.sum_quadraticChar_comp_eq_zero_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:48.777458+00:00
-- url     : https://prove2.me/submissions/f162c464-4452-4d1a-9f78-eff3f71d7493

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
import Theorems.hex_75.hex_e1.Thm_BSDDeuring_sum_quadraticChar_comp_eq_mul_of_odd

set_option autoImplicit true
open BSDDeuring
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
namespace BSDDeuring
theorem _root_.solution (hF : quadraticChar F (-1) = -1) {f : F → F}
    (hf : Function.Odd f) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h := sum_quadraticChar_comp_eq_mul_of_odd hf
  rw [hF] at h
  linarith
end BSDDeuring
