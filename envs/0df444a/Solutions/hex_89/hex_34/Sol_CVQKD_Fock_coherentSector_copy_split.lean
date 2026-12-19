-- Prove2me | solution 1 for CVQKD.Fock.coherentSector_copy_split
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:11.02148+00:00
-- url     : https://prove2.me/submissions/4437e944-615c-4fc9-a106-0cc3d64dfc38

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Theorems.hex_0a.hex_f5.Thm_CVQKD_Fock_modeUnionTensorIsometry_polynomial

noncomputable section

section
open scoped BigOperators ComplexConjugate TensorProduct
open MvPolynomial Matrix

namespace CVQKD.Fock

variable {M N : Type*}

variable [DecidableEq M] [DecidableEq N]

private theorem factorial_inv_mul_choose (k j : ℕ) (hj : j ≤ k) :
    (k.factorial : ℂ)⁻¹ * (k.choose j : ℂ) =
      (j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹ := by
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (k.choose j : ℂ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  field_simp
  linear_combination hc

/-- Binomial convolution with the exact exponential factorial coefficients. -/
private theorem polynomialVector_divided_add_pow {ι : Type*} [DecidableEq ι]
    (p q : MvPolynomial ι ℂ) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ • polynomialVector ((p + q) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹) •
          polynomialVector (p ^ j * q ^ (k - j)) := by
  rw [add_pow, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← MvPolynomial.C_eq_coe_nat, mul_comm _ (C (k.choose j : ℂ)),
    ← smul_eq_C_mul, map_smul, smul_smul, factorial_inv_mul_choose k j hjk]
end CVQKD.Fock
end

open scoped BigOperators ComplexConjugate TensorProduct
open MvPolynomial Matrix
open CVQKD
open CVQKD.Fock
variable {M N : Type*}
variable [DecidableEq M] [DecidableEq N]

theorem solution (n m k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    modeRename (splitModes n m) (coherentSector (n + m) k A) =
      ∑ j ∈ Finset.range (k + 1),
        modeUnionTensorIsometry (coherentSector n j A ⊗ₜ[ℂ] coherentSector m (k - j) A) := by
  simp only [coherentSector, map_smul, modeRename_polynomial,
    map_pow, coupling_copyMatrix_split]
  rw [polynomialVector_divided_add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [TensorProduct.smul_tmul_smul, map_smul, modeUnionTensorIsometry_polynomial,
    map_pow, map_pow]
