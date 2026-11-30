-- Prove2me | solution 1 for WeylAlgebra.eq_zero_of_rep_nf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:07:49.46623+00:00
-- url     : https://prove2.me/submissions/b67d77a0-7111-4047-854c-3b75851d17bf

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_89.hex_ed.Thm_WeylAlgebra_nf_C
public import Theorems.hex_f9.hex_7a.Thm_WeylAlgebra_nf_mul_x_sub
public import Theorems.hex_b1.hex_98.Thm_WeylAlgebra_totalDegree_pderiv_le
public import Theorems.hex_3d.hex_83.Thm_WeylAlgebra_eq_C_of_pderiv_eq_zero
public import Theorems.hex_e2.hex_47.Thm_P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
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
variable [IsDomain R] [CharZero R]
namespace WeylAlgebra
theorem _root_.solution (P : MvPolynomial σ (MvPolynomial σ R)) (h : rep R σ (nf P) = 0) :
    P = 0 := by
  suffices ∀ d, ∀ P : MvPolynomial σ (MvPolynomial σ R), P.totalDegree ≤ d →
      rep R σ (nf P) = 0 → P = 0 from this _ P le_rfl h
  have const : ∀ P : MvPolynomial σ (MvPolynomial σ R), P = C (P.coeff 0) →
      rep R σ (nf P) = 0 → P = 0 := by
    intro P hP h
    rw [hP, nf_C] at h
    have := congrArg (fun f => f 1) h
    simp only [rep_ι_apply, mul_one, LinearMap.zero_apply] at this
    rw [hP, this, map_zero]
  intro d
  induction d with
  | zero =>
    intro P hP h
    exact const P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP)) h
  | succ d ih =>
    intro P hP h
    refine const P (eq_C_of_pderiv_eq_zero P fun i => ih _ (totalDegree_pderiv_le i P hP) ?_) h
    have := congrArg (rep R σ) (nf_mul_x_sub i P)
    rw [map_sub, map_mul, map_mul, h, zero_mul, mul_zero, sub_zero, map_neg] at this
    exact neg_eq_zero.mp this.symm
end WeylAlgebra
