-- Prove2me | solution 2 for Nikodym.MultiQuad.reduce_intCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:49.029816+00:00
-- url     : https://prove2.me/submissions/71edbf30-d354-4b9d-9174-9e37996590df

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
theorem solution (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (z : ℤ) :
    reduce r s hs z = z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
