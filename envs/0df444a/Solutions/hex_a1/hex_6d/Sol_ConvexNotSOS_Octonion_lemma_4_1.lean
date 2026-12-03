-- Prove2me | solution 1 for ConvexNotSOS.Octonion.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:40.624673+00:00
-- url     : https://prove2.me/submissions/a847cb7b-be42-4f87-a8cd-324e9d9e5713

import Definitions.hex_d9.hex_ea.Def_ConvexNotSOS_Octonion_Symmetry

namespace ConvexNotSOS.Octonion
open MvPolynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem eval_qPoly (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) :
    evalM X (qPoly k) = qForm X := by
  simp [evalM, qPoly, qForm, csForm, nx, ny, ip, omul, oconj, xc, yc,
    Xvar, Rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, MvPolynomial.algebraMap_eq]

private theorem column_S_eight (z : Fin 16 → ℝ) :
    (∑ c : Fin 16, ∑ r : Fin 16, z r * S 8 r c * z c) =
    (∑ a : Fin 8, z ⟨a.val, by omega⟩ ^ 2) -
    (∑ a : Fin 8, z ⟨a.val + 8, by omega⟩ ^ 2) := by
  norm_num [S, Fin.sum_univ_succ]
  ring!

private theorem column_S_small (z : Fin 16 → ℝ) (i : Fin 8) :
    (∑ c : Fin 16, ∑ r : Fin 16, z r * S i.castSucc r c * z c) =
    (if i = 0 then 2 else -2) *
      omul (oconj (fun a : Fin 8 => z ⟨a.val, by omega⟩))
        (fun a : Fin 8 => z ⟨a.val + 8, by omega⟩) i := by
  fin_cases i <;>
    norm_num [S, omul, oconj, Rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring!

private theorem trace_XX (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) :
    Matrix.trace (X * X.transpose) = nx X + ny X := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  unfold nx ny xc yc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  norm_num [Fin.sum_univ_succ]
  ring!

private theorem trace_S_eight (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) :
    Matrix.trace (X.transpose * S 8 * X) = nx X - ny X := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp_rw [column_S_eight]
  simp only [Finset.sum_sub_distrib]
  rfl

private theorem trace_S_small (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) (i : Fin 8) :
    Matrix.trace (X.transpose * S i.castSucc * X) =
      (if i = 0 then 2 else -2) * ip X i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp_rw [column_S_small]
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rfl

private theorem sum_trace_sq (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) :
    (∑ i : Fin 9, (Matrix.trace (X.transpose * S i * X)) ^ 2) =
      4 * (∑ a : Fin 8, ip X a ^ 2) + (nx X - ny X) ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [trace_S_small]
  have he : ∀ i : Fin 8, ((if i = 0 then 2 else -2) * ip X i) ^ 2 =
      4 * ip X i ^ 2 := by
    intro i
    by_cases hi : i = 0 <;> simp [hi] <;> ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hlast : Fin.last 8 = (8 : Fin 9) := rfl
  simp only [hlast, trace_S_eight]

end ConvexNotSOS.Octonion

open ConvexNotSOS.Octonion

theorem solution (k : ℕ) (X : Matrix (Fin 16) (Fin k) ℝ) :
    evalM X (qPoly k) =
      (1 / 2 : ℝ) * (Matrix.trace (X * X.transpose)) ^ 2 -
      (1 / 4 : ℝ) * ∑ i : Fin 9,
        (Matrix.trace (X.transpose * S i * X)) ^ 2 := by
  rw [eval_qPoly, trace_XX, sum_trace_sq]
  simp only [qForm, csForm, Algebra.algebraMap_self_apply]
  ring!

