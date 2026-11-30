-- Prove2me | solution 1 for P2M_WeylAlgebra___mul_nf_mem_4405c71577c3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:28.20503+00:00
-- url     : https://prove2.me/submissions/1a0ed1c6-7f2a-411a-9828-1f5bf2a41392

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
theorem _root_.solution (a : MvPolynomial σ R) (P : MvPolynomial σ (MvPolynomial σ R)) :
    ι R σ a * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c => exact ⟨monomial b (a * c), by simp [mul_assoc]⟩
  | add P Q hP hQ => simpa [mul_add] using AddSubgroup.add_mem _ hP hQ
end WeylAlgebra
