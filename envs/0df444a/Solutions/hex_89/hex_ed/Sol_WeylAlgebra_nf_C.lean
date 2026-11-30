-- Prove2me | solution 1 for WeylAlgebra.nf_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:26.56631+00:00
-- url     : https://prove2.me/submissions/109904b2-3ba6-42fd-ae1e-5f18c9d72cf2

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply


attribute [local simp] WeylAlgebra.nf_monomial

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
namespace WeylAlgebra
theorem _root_.solution (c : MvPolynomial σ R) : nf (C c) = ι R σ c := by
  rw [← monomial_zero', nf_monomial]
  simp
end WeylAlgebra
