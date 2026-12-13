-- Prove2me | solution 2 for Palomar.spinIsometryEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.828185+00:00
-- url     : https://prove2.me/submissions/84ce8320-078d-49d5-af11-073a8a4b138f

import Mathlib
import Definitions.hex_de.hex_1f.Def_Spinor
import Definitions.hex_79.hex_a6.Def_Spinor_Solution
set_option autoImplicit false
open Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]
theorem solution (x : spinGroup Q) (m : V) :
    spinIsometryEquiv Q x m = spinLinearEquiv Q x m := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold spinIsometryEquiv; try unfold spinLinearEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
