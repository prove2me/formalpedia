-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_gen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:56:20.000354+00:00
-- url     : https://prove2.me/submissions/798c6eef-d861-462f-9db7-b5a5d68f5b9a

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (j : Fin m) :
    conj r ε (gen r j) = ((ε j : ℤ) : Order r) * gen r j := by
  simp [conj, gen]
end Nikodym.MultiQuad
