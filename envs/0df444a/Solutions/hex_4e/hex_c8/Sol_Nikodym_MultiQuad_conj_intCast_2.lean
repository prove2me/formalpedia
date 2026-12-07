-- Prove2me | solution 2 for Nikodym.MultiQuad.conj_intCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:54.496538+00:00
-- url     : https://prove2.me/submissions/2ce3e563-87d7-45e9-aa2a-b4003f4733aa

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
theorem solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : conj r ε z = z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
