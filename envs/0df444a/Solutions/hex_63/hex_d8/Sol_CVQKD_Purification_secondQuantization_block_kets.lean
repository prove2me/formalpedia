-- Prove2me | solution 1 for CVQKD.Purification.secondQuantization_block_kets
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:40.930508+00:00
-- url     : https://prove2.me/submissions/4593acc9-868b-4400-95e9-5802aa607591

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Theorems.hex_0a.hex_f5.Thm_CVQKD_Fock_modeUnionTensorIsometry_polynomial

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [DecidableEq M] [DecidableEq N] in
private theorem substitution_fromBlocks_left (A : Matrix M M ℂ) (B : Matrix N N ℂ)
    (p : MvPolynomial M ℂ) :
    linearSubstitution (Matrix.fromBlocks A 0 0 B) (rename Sum.inl p) =
      rename Sum.inl (linearSubstitution A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, hp, linearSubstitution_X, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul]

omit [DecidableEq M] [DecidableEq N] in
private theorem substitution_fromBlocks_right (A : Matrix M M ℂ) (B : Matrix N N ℂ)
    (p : MvPolynomial N ℂ) :
    linearSubstitution (Matrix.fromBlocks A 0 0 B) (rename Sum.inr p) =
      rename Sum.inr (linearSubstitution B p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, hp, linearSubstitution_X, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul]

private theorem secondQuantization_block_polynomials (U : Matrix.unitaryGroup M ℂ)
    (V : Matrix.unitaryGroup N ℂ) (p : MvPolynomial M ℂ) (q : MvPolynomial N ℂ) :
    secondQuantization (blockUnitary U V)
      (modeUnionTensorIsometry (polynomialVector p ⊗ₜ[ℂ] polynomialVector q)) =
        modeUnionTensorIsometry
          (secondQuantization U (polynomialVector p) ⊗ₜ[ℂ]
            secondQuantization V (polynomialVector q)) := by
  simp only [modeUnionTensorIsometry_polynomial, secondQuantization_polynomial]
  change polynomialVector (linearSubstitution (Matrix.fromBlocks U.val 0 0 V.val)
    (rename Sum.inl p * rename Sum.inr q)) = _
  rw [map_mul, substitution_fromBlocks_left, substitution_fromBlocks_right]
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem solution (U : Matrix.unitaryGroup M ℂ)
    (V : Matrix.unitaryGroup N ℂ) (a : Occupation M) (b : Occupation N) :
    secondQuantization (blockUnitary U V)
      (modeUnionTensorIsometry (occupationKet a ⊗ₜ[ℂ] occupationKet b)) =
        modeUnionTensorIsometry
          (secondQuantization U (occupationKet a) ⊗ₜ[ℂ] secondQuantization V (occupationKet b)) := by
  let p : MvPolynomial M ℂ := monomial a (occupationWeight a : ℂ)⁻¹
  let q : MvPolynomial N ℂ := monomial b (occupationWeight b : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet a := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos a).ne'), one_smul]
  have hq : polynomialVector q = occupationKet b := by
    simp only [q, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos b).ne'), one_smul]
  rw [← hp, ← hq]
  exact secondQuantization_block_polynomials U V p q
