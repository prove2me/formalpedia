-- Prove2me | solution 1 for WeylAlgebra.rep_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:56:14.402286+00:00
-- url     : https://prove2.me/submissions/49c69dd7-f3cc-4bee-be45-7cf4ec23d0c0

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (v : σ ⊕ σ) : rep R σ (of R v) = repGen R σ v := by
  rw [rep, of, mkAlgHom]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R (FreeAlgebra.lift R (repGen R σ)) _
    (FreeAlgebra.ι R v)).trans (FreeAlgebra.lift_ι_apply _ _)
end WeylAlgebra
