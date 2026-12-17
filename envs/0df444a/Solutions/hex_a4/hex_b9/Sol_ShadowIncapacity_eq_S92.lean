-- Prove2me | solution 1 for ShadowIncapacity.eq_S92
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:40:41.799186+00:00
-- url     : https://prove2.me/submissions/631381d7-cc7d-4331-9a1e-afe3dbdeb5b2

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Closed form of the partial transpose of the Choi state. -/
private lemma ptA_choi : ptA choiStateΛ =
    (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [ptA, choiStateΛ, ShadowIncapacity.ampR, Matrix.of_apply, Λ, maxEnt, swapOp,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply]
  fin_cases a <;> fin_cases u <;> fin_cases b <;> fin_cases v <;>
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

/-- Eigenvectors of `ptA choiStateΛ` (columns). -/
private noncomputable def P4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ :=
  ![![![![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(1 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(1 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(1 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (1 : ℂ), (0 : ℂ)]]],
    ![![![(1 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(-1 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(-1 : ℂ), (1 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1 : ℂ)]]],
    ![![![(0 : ℂ), (1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (-1 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (-1 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (-1 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)]]]]

/-- The inverse of the eigenvector matrix. -/
private noncomputable def Q4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ :=
  ![![![![(0 : ℂ), (1/2 : ℂ), (0 : ℂ)], ![(1/2 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (1/2 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(1/2 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1/2 : ℂ)], ![(0 : ℂ), (1/2 : ℂ), (0 : ℂ)]]],
    ![![![(2/3 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (-1/3 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (-1/3 : ℂ)]], ![![(1/3 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (1/3 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (-2/3 : ℂ)]], ![![(1/3 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (1/3 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1/3 : ℂ)]]],
    ![![![(0 : ℂ), (1/2 : ℂ), (0 : ℂ)], ![(-1/2 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (1/2 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(-1/2 : ℂ), (0 : ℂ), (0 : ℂ)]], ![![(0 : ℂ), (0 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1/2 : ℂ)], ![(0 : ℂ), (-1/2 : ℂ), (0 : ℂ)]]]]

private noncomputable def Pm : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := Matrix.of fun x y => P4 x.1 x.2 y.1 y.2
private noncomputable def Qm : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := Matrix.of fun x y => Q4 x.1 x.2 y.1 y.2

/-- The eigenvalues, in the order of the columns of `Pm`. -/
private noncomputable def dv : Fin 3 × Fin 3 → ℂ := fun c =>
  if c.1 = 0 ∨ c = (1, 0) ∨ c = (1, 1) then 1 / 4 else if c = (1, 2) then 0 else -1 / 12

private lemma PQ : Pm * Qm = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Pm, Qm, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [P4, Q4] <;> norm_num

private lemma AP : (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) * Pm =
    Pm * Matrix.diagonal dv := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_diagonal]
  simp only [Pm, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, swapOp, maxEnt]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [P4, dv, Matrix.one_apply] <;> norm_num

open Polynomial in
private lemma charpoly_eq : (ptA choiStateΛ).charpoly =
    (X - C (1 / 4 : ℂ)) ^ 5 * X * (X - C (-1 / 12 : ℂ)) ^ 3 := by
  have hQP : Qm * Pm = 1 := mul_eq_one_comm.1 PQ
  have hA : ptA choiStateΛ = Pm * (Matrix.diagonal dv * Qm) := by
    rw [ptA_choi]
    calc (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3))
        = (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) * (Pm * Qm) := by
          rw [PQ, Matrix.mul_one]
      _ = ((1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) * Pm) * Qm := by
          rw [Matrix.mul_assoc]
      _ = Pm * Matrix.diagonal dv * Qm := by rw [AP]
      _ = Pm * (Matrix.diagonal dv * Qm) := by rw [Matrix.mul_assoc]
  rw [hA, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one, Matrix.charpoly_diagonal]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_three, dv]
  simp
  ring

open Polynomial in
private lemma roots_eq : ((X - C (1 / 4 : ℂ)) ^ 5 * X * (X - C (-1 / 12 : ℂ)) ^ 3).roots =
    Multiset.replicate 5 (1 / 4 : ℂ) + {0} + Multiset.replicate 3 (-1 / 12 : ℂ) := by
  have h1 : (X - C (1 / 4 : ℂ)) ^ 5 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have h3 : (X - C (-1 / 12 : ℂ)) ^ 3 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [roots_mul (mul_ne_zero (mul_ne_zero h1 X_ne_zero) h3), roots_mul (mul_ne_zero h1 X_ne_zero),
    roots_pow, roots_pow, roots_X_sub_C, roots_X_sub_C, roots_X, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

private lemma not_psd : ¬ (ptA choiStateΛ).PosSemidef := by
  intro h
  let v : Fin 3 × Fin 3 → ℂ := fun x => if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0
  have hv := h.dotProduct_mulVec_nonneg v
  rw [ptA_choi] at hv
  simp [v, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, swapOp, maxEnt,
    Matrix.one_apply] at hv
  rw [Complex.le_def] at hv
  norm_num at hv

/-- **Eq. (S92)** (NPT Choi state; arXiv:2607.24693v3, p. S18). The partial transpose on `A` of the
normalized Choi state `ω^Λ_{AB} = (id_A ⊗ Λ_{A'→B})(Φ_{AA'})` is
`(ω^Λ)^{T_A} = (1/12)(1_{AB} + 2F_{AB} − 3Φ_{AB})`, its spectrum (with multiplicity) is
`{(1/4)^{×5}, 0, (−1/12)^{×3}}`, and in particular the Choi state is NPT. -/
theorem solution :
    ptA choiStateΛ = (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) ∧
    (ptA choiStateΛ).charpoly.roots =
      Multiset.replicate 5 (1 / 4 : ℂ) + {0} + Multiset.replicate 3 (-1 / 12 : ℂ) ∧
    ¬ (ptA choiStateΛ).PosSemidef :=
  ⟨ptA_choi, by rw [charpoly_eq, roots_eq], not_psd⟩
