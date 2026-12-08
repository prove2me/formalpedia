-- Prove2me | solution 3 for Nikodym.MultiQuad.conj_intCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:55.30393+00:00
-- url     : https://prove2.me/submissions/a63a232f-1ebe-46e6-80af-8a17a5ab0301

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
theorem solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : conj r ε z = z := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold conj; first | rfl | omega | ring | norm_num | simp_all | grind)
