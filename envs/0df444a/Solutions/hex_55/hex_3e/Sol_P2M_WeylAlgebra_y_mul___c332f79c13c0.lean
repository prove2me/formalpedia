-- Prove2me | solution 1 for P2M_WeylAlgebra_y_mul___c332f79c13c0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:48:35.545343+00:00
-- url     : https://prove2.me/submissions/bf43e6e4-9fe6-4a96-8007-1bc272185daa

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_1b.hex_24.Thm_WeylAlgebra_y_mul_x
public import Theorems.hex_7b.hex_4e.Thm_P2M_WeylAlgebra_x_commute___c3dacaa68655

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (j : σ) (p : MvPolynomial σ R) :
    y R j * ι R σ p = ι R σ p * y R j - ι R σ (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, hp, hq, add_mul]
    abel
  | mul_X p i hp =>
    have hc := (x_commute_ι (R := R) i (pderiv j p)).eq
    rw [map_mul, ι_X, ← mul_assoc, hp, sub_mul, mul_assoc, y_mul_x, Derivation.leibniz,
      pderiv_X]
    by_cases h : i = j
    · subst h
      simp only [Pi.single_eq_same, ite_true, smul_eq_mul, mul_one, map_add, map_mul, ι_X]
      rw [hc]
      noncomm_ring
    · simp only [Pi.single_apply, h, ite_false, smul_eq_mul, mul_zero,
        map_mul, ι_X, zero_add]
      rw [hc]
      noncomm_ring
end WeylAlgebra
