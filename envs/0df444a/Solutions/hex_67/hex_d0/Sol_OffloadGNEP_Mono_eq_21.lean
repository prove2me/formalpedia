-- Prove2me | solution 1 for OffloadGNEP.Mono.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:21:03.106149+00:00
-- url     : https://prove2.me/submissions/9296f3c4-8e0a-445f-a448-6226873daa2c

import Mathlib
import Definitions.hex_ab.hex_e8.Def_OffloadGNEP_Mono_Setting

set_option autoImplicit false

open OffloadGNEP.Mono Polynomial
open scoped Matrix

theorem solution {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    (Matrix.vecMulVec v ones + Matrix.vecMulVec ones v).charpoly =
      X ^ (N - 2) * (X ^ 2 - C (2 * ∑ u, v u) * X +
        C ((∑ u, v u) ^ 2 - (N : ℝ) * eucNorm v ^ 2)) := by
  classical
  let A : Matrix (Fin N) (Fin 2) ℝ := fun i j => if j = 0 then v i else 1
  let B : Matrix (Fin 2) (Fin N) ℝ := fun i j => if i = 0 then 1 else v j
  have hAB : A * B = Matrix.vecMulVec v ones + Matrix.vecMulVec ones v := by
    ext i j
    change (∑ k : Fin 2, A i k * B k j) = v i * 1 + 1 * v j
    simp [A, B, Fin.sum_univ_two]
  have h00 : (B * A) 0 0 = ∑ u, v u := by
    rw [Matrix.mul_apply]
    simp [A, B]
  have h01 : (B * A) 0 1 = (N : ℝ) := by
    rw [Matrix.mul_apply]
    simp [A, B]
  have h10 : (B * A) 1 0 = ∑ u, v u ^ 2 := by
    rw [Matrix.mul_apply]
    simp [A, B, pow_two]
  have h11 : (B * A) 1 1 = ∑ u, v u := by
    rw [Matrix.mul_apply]
    simp [A, B]
  have hnorm : eucNorm v ^ 2 = ∑ u, v u ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun u _ => sq_nonneg (v u))
  have htrace : (B * A).trace = 2 * ∑ u, v u := by
    rw [Matrix.trace_fin_two, h00, h11]
    ring
  have hdet : (B * A).det = (∑ u, v u) ^ 2 - (N : ℝ) * eucNorm v ^ 2 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11, hnorm]
    ring
  rw [← hAB, Matrix.charpoly_mul_comm_of_le A B (by simpa using hN)]
  simp only [Fintype.card_fin, Matrix.charpoly_fin_two, htrace, hdet]
