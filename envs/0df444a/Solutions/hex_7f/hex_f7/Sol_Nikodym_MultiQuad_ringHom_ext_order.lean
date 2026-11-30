-- Prove2me | solution 1 for Nikodym.MultiQuad.ringHom_ext_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:06:17.081516+00:00
-- url     : https://prove2.me/submissions/2b62aebb-d63e-4677-8a4e-09570d81ef58

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution {R : Type*} [CommRing R] {r : Fin m → ℕ}
    {f g : Order r →+* R} (hX : ∀ j, f (gen r j) = g (gen r j)) : f = g := by
  refine Ideal.Quotient.ringHom_ext ?_
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, mk_C, map_intCast, map_intCast]
  · intro j
    simpa [RingHom.comp_apply, gen] using hX j
end Nikodym.MultiQuad
