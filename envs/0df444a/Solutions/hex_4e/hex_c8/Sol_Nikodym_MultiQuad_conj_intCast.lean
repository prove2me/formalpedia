-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_intCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:56:13.362044+00:00
-- url     : https://prove2.me/submissions/e68d523a-c6ba-4880-b72e-0d6885908ea0

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : conj r ε z = z :=
  map_intCast _ _
end Nikodym.MultiQuad
