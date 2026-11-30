-- Prove2me | solution 1 for DixJac.det_jacobian_cG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:49.572058+00:00
-- url     : https://prove2.me/submissions/73a0b2f5-f42a-4bbb-af84-1b02a2a19e92

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial WeylAlgebra JacobianConjecture
open DixJac
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]
namespace DixJac
theorem _root_.solution : (cG (K := K)).Jacobian.det = 1 := by
  simp only [cG, MvPolynomial.RegularFunction.Jacobian,
    ← map_ofNat (C : K →+* MvPolynomial (Fin 3) K),
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_neg,
    Derivation.map_one_eq_zero, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [map_ofNat]
  ring
end DixJac
