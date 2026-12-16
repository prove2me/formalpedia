-- Prove2me | solution 1 for ChoiSandwich.idTensorSuperop_pureDensity
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:08.479733+00:00
-- url     : https://prove2.me/submissions/5ce83548-5ba6-4749-844a-7d2c887b2f5f

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace LIB

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- A vector on reference-input, read as a matrix. -/
def reshape (psi : I × I → ℂ) : Matrix I I ℂ := Matrix.of fun r i => psi (r, i)

/-- **The Choi sandwich.** Extending a Kraus map by an untouched reference and feeding it a pure
state is the Choi matrix conjugated by the reshaped vector tensored with an identity. -/
theorem idTensorSuperop_pureDensity {m : ℕ} (K : Fin m → Matrix O I ℂ) (psi : I × I → ℂ) :
    idTensorSuperop (R := I) (krausApply K) (Matrix.of fun p q => psi p * conj (psi q))
      = (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) * choi (krausApply K)
        * (reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ := by
  have hexp : ∀ (X Y Z : Matrix (I × O) (I × O) ℂ) (p q : I × O),
      (X * Y * Z) p q = ∑ a, ∑ b, X p a * Y a b * Z b q := by
    intro X Y Z p q
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  ext p q
  obtain ⟨r, o⟩ := p
  obtain ⟨r', o'⟩ := q
  have hL : idTensorSuperop (R := I) (krausApply K)
      (Matrix.of fun p q => psi p * conj (psi q)) (r, o) (r', o')
      = ∑ j, ∑ i', ∑ i, K j o i * (psi (r, i) * conj (psi (r', i'))) * conj (K j o' i') := by
    rw [idTensorSuperop]
    simp only [Matrix.of_apply, krausApply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  have hR : ((reshape psi ⊗ₖ (1 : Matrix O O ℂ)) * choi (krausApply K)
      * (reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ) (r, o) (r', o')
      = ∑ i, ∑ i', psi (r, i) * (∑ j, K j o i * conj (K j o' i')) * conj (psi (r', i')) := by
    rw [hexp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcollapse : ∀ (k : O), (∑ b : I × O, (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) (r, o) (i, k)
        * choi (krausApply K) (i, k) b
        * ((reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ) b (r', o'))
        = ∑ i', (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) (r, o) (i, k)
          * choi (krausApply K) (i, k) (i', o') * conj (psi (r', i')) := by
      intro k
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      rw [Finset.sum_eq_single o']
      · simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, reshape, Matrix.of_apply,
          Matrix.one_apply_eq, mul_one, RCLike.star_def]
      · intro b _ hb
        simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ o') h
    rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hcollapse k)]
    rw [Finset.sum_eq_single o]
    · refine Finset.sum_congr rfl (fun i' _ => ?_)
      simp only [Matrix.kronecker_apply, reshape, Matrix.of_apply, Matrix.one_apply_eq, mul_one,
        choi, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, RCLike.star_def]
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, ite_and, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    · intro b _ hb
      simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [hL, hR, Finset.sum_comm]
  have hswap : ∀ y : I, (∑ x : Fin m, ∑ i : I,
      K x o i * (psi (r, i) * conj (psi (r', y))) * conj (K x o' y))
      = ∑ i : I, ∑ x : Fin m,
        K x o i * (psi (r, i) * conj (psi (r', y))) * conj (K x o' y) :=
    fun _ => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hswap y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

end LIB


theorem solution {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {m : ℕ} (K : Fin m → Matrix O I ℂ) (psi : I × I → ℂ) :
    idTensorSuperop (R := I) (krausApply K) (Matrix.of fun p q => psi p * conj (psi q))
      = ((Matrix.of fun r i => psi (r, i) : Matrix I I ℂ) ⊗ₖ (1 : Matrix O O ℂ))
          * choi (krausApply K)
          * ((Matrix.of fun r i => psi (r, i) : Matrix I I ℂ) ⊗ₖ (1 : Matrix O O ℂ))ᴴ :=
  LIB.idTensorSuperop_pureDensity K psi

end
