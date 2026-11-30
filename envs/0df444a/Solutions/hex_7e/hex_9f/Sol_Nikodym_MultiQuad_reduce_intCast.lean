-- Prove2me | solution 1 for Nikodym.MultiQuad.reduce_intCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:35:43.856731+00:00
-- url     : https://prove2.me/submissions/dcd7da49-fbb2-4717-ad61-559fcdff4020

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre

set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (z : ℤ) :
    reduce r s hs z = z :=
  map_intCast _ _
end Nikodym.MultiQuad
