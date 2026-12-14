-- Prove2me | solution 1 for SchmidtKPos.exists_map_eq_choi
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:52.189245+00:00
-- url     : https://prove2.me/submissions/9e946360-dea1-48a6-8e7f-6e2c4e8ecec5

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_c9.hex_d2.Def_QAlgorithms_Papers_Independent_Dependency50_P50
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67

open scoped Matrix ComplexConjugate ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P50 (PreservesHermiticity)
open QAlgorithms.Papers.Independent.Information100.P67 (maximallyEntangledKey)

private lemma entangled_block {n : ℕ} (i j k l : Fin n) :
    QAlgorithms.pureDensity (maximallyEntangledKey n) (i, k) (j, l) =
      if i = k then (if j = l then (n : ℂ)⁻¹ else 0) else 0 := by
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [QAlgorithms.pureDensity, maximallyEntangledKey, hi, hj]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

theorem solution {n : ℕ} (H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hH : H.IsHermitian) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      PreservesHermiticity Λ ∧
        QAlgorithms.idTensorSuperop (R := Fin n) (⇑Λ)
          (QAlgorithms.pureDensity (maximallyEntangledKey n)) = H := by
  let Λ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun A => Matrix.of fun a b =>
        ∑ i, ∑ j, A i j * ((n : ℂ) * H (i, a) (j, b))
      map_add' := by
        intro A B
        ext a b : 1
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        ext a b : 1
        simp [Finset.mul_sum, mul_assoc] }
  refine ⟨Λ, ?_, ?_⟩
  · intro A hA
    apply Matrix.IsHermitian.ext
    intro a b
    change star (∑ i, ∑ j, A i j * ((n : ℂ) * H (i, b) (j, a))) =
      ∑ i, ∑ j, A i j * ((n : ℂ) * H (i, a) (j, b))
    simp only [star_sum, star_mul', star_natCast, hA.apply, hH.apply]
    exact Finset.sum_comm
  · apply Matrix.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    have hn : (n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    change (∑ k, ∑ l, QAlgorithms.pureDensity (maximallyEntangledKey n) (i, k) (j, l) *
      ((n : ℂ) * H (k, a) (l, b))) = H (i, a) (j, b)
    simp [entangled_block, ite_mul, ← mul_assoc, hn]
