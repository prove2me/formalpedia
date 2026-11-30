-- Prove2me | solution 1 for WeylAlgebra.bcw_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:15:25.602901+00:00
-- url     : https://prove2.me/submissions/71511e26-56fb-4e91-ae1e-f725e9eb9cf9

module
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)
variable {F}
namespace WeylAlgebra
theorem _root_.solution (hJ : IsUnit F.Jacobian.det) (v : σ ⊕ σ) :
    bcw hJ (of R v) = bcwGen (F := F) F.Jacobian⁻¹ v := by
  rw [bcw, of, mkAlgHom]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R (FreeAlgebra.lift R (bcwGen F.Jacobian⁻¹)) _
    (FreeAlgebra.ι R v)).trans (FreeAlgebra.lift_ι_apply _ _)
end WeylAlgebra
