-- Prove2me | solution 1 for SchmidtKPos.trace_choi_mul_eq_dual
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:14.967311+00:00
-- url     : https://prove2.me/submissions/334528d9-7111-4e46-a7ad-8f744f76a416

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_78.hex_45.Def_SchmidtKPos_dualMap
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67

open scoped Matrix ComplexConjugate ComplexOrder
open SchmidtKPos
open QAlgorithms.Papers.Independent.Information100.P67 (maximallyEntangledKey)

private lemma trace_transfer {n : ℕ}
    (Λ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (Λ A * B).trace = (A * dualMap Λ B).trace := by
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add P Q hP hQ =>
    rw [map_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hP, hQ]
  | h_std_basis i j c =>
    have hc : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [Matrix.trace_single_mul, hc, map_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_mul_comm]
    rfl

private lemma trace_by_blocks {n : ℕ}
    (X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (X * Y).trace = ∑ a : Fin n, ∑ b : Fin n,
      (X.submatrix (Prod.mk a) (Prod.mk b) * Y.submatrix (Prod.mk b) (Prod.mk a)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma tensor_trace_transfer {n : ℕ}
    (Λ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (QAlgorithms.idTensorSuperop (R := Fin n) Λ X * Y).trace =
      (X * QAlgorithms.idTensorSuperop (R := Fin n) (dualMap Λ) Y).trace := by
  rw [trace_by_blocks, trace_by_blocks]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact trace_transfer Λ (X.submatrix (Prod.mk a) (Prod.mk b))
    (Y.submatrix (Prod.mk b) (Prod.mk a))

theorem solution {n : ℕ}
    (Λ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (QAlgorithms.idTensorSuperop (R := Fin n) (⇑Λ)
        (QAlgorithms.pureDensity (maximallyEntangledKey n)) * ρ).trace =
      star (WithLp.ofLp (maximallyEntangledKey n)) ⬝ᵥ
        (QAlgorithms.idTensorSuperop (R := Fin n) (⇑(dualMap Λ)) ρ *ᵥ
          WithLp.ofLp (maximallyEntangledKey n)) := by
  have hψ (ψ : EuclideanSpace ℂ (Fin n × Fin n)) :
      QAlgorithms.pureDensity ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := rfl
  rw [tensor_trace_transfer, Matrix.trace_mul_comm, hψ, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm]
