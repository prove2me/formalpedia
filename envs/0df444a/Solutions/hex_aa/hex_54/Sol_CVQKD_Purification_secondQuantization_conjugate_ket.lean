-- Prove2me | solution 1 for CVQKD.Purification.secondQuantization_conjugate_ket
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:45.854721+00:00
-- url     : https://prove2.me/submissions/2e0cdf15-7c81-4a8a-a061-d6366b5e2705

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
private theorem conjugate_substitution (A : Matrix M M ℂ) (p : MvPolynomial M ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (linearSubstitution A p) =
      linearSubstitution (A.map (starRingEnd ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, linearSubstitution_X, map_sum, map_X, Matrix.map_apply, hp]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [MvPolynomial.smul_eq_C_mul]

omit [Fintype M] in
private theorem polynomialVector_conjugate (p : MvPolynomial M ℂ) (d : Occupation M) :
    polynomialVector (MvPolynomial.map (starRingEnd ℂ) p) d = conj (polynomialVector p d) := by
  simp [polynomialVector_apply, MvPolynomial.coeff_map]
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (U : Matrix.unitaryGroup M ℂ)
    (a b : Occupation M) :
    secondQuantization (Matrix.UnitaryGroup.map_star U) (occupationKet b) a =
      conj (secondQuantization U (occupationKet b) a) := by
  let p : MvPolynomial M ℂ := monomial b (occupationWeight b : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet b := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos b).ne'), one_smul]
  have hpc : MvPolynomial.map (starRingEnd ℂ) p = p := by
    simp [p]
  rw [← hp, secondQuantization_polynomial, secondQuantization_polynomial]
  rw [← polynomialVector_conjugate, conjugate_substitution, hpc]
  rfl
