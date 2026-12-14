-- Prove2me | solution 1 for ShadowIncapacity.proposition_S18
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:04.961501+00:00
-- url     : https://prove2.me/submissions/08ccfae4-6115-42ce-ac65-4f793141fc50

import Mathlib
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation

open ShadowIncapacity Matrix
open scoped ComplexOrder Kronecker BigOperators

private lemma basic_products :
    encVᴴ * encV = 1 ∧
    decR0 * decR0ᴴ = 1 ∧
    decR1 * decR1ᴴ = Matrix.single 0 0 1 ∧
    decR0 * encV = Matrix.single 0 1 1 ∧
    decR1 * encV = Matrix.single 0 0 1 ∧
    decR0 * encVᴴᵀ = Matrix.single 0 1 1 - Matrix.single 1 0 1 ∧
    decR1 * encVᴴᵀ = 0 := by
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, encV, decR0, decR1, gvec, kvec]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq, inv_pow, hs]

private lemma decode_channel (Y : Op (Fin 3)) :
    decR (Λ Y) = (1 / 2 : ℂ) • decR Y +
      (1 / 4 : ℂ) • (Y.trace • decR 1 - decR Yᵀ) := by
  simp only [Λ, decR, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub]
  abel

private lemma decode_encoded (W : Matrix (Fin 3) (Fin 2) ℂ) (X : Op (Fin 2)) :
    decR (W * X * Wᴴ) =
      (decR0 * W) * X * (decR0 * W)ᴴ + (decR1 * W) * X * (decR1 * W)ᴴ := by
  simp only [decR, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma channel_formula (X : Op (Fin 2)) :
    Cq X = !![X 0 0 + 3 / 4 * X 1 1, 1 / 4 * X 0 1;
              1 / 4 * X 1 0, 1 / 4 * X 1 1] := by
  obtain ⟨hv, h0, h1, hv0, hv1, hw0, hw1⟩ := basic_products
  have hid : decR 1 = 1 + Matrix.single 0 0 1 := by
    simp only [decR, Matrix.mul_one, h0, h1]
  have ht : (encV * X * encVᴴ)ᵀ = encVᴴᵀ * Xᵀ * (encVᴴᵀ)ᴴ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  unfold Cq
  rw [decode_channel, Matrix.trace_mul_cycle, hv, Matrix.one_mul, hid, ht,
    decode_encoded, decode_encoded, hv0, hv1, hw0, hw1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.single_apply]
  all_goals ring

theorem solution :
    Cq (Matrix.single 0 0 1) = Matrix.single 0 0 1 ∧
    Cq (Matrix.single 1 1 1) = (3 / 4 : ℂ) • Matrix.single 0 0 1 + (1 / 4 : ℂ) • Matrix.single 1 1 1 ∧
    Cq (Matrix.single 0 1 1) = (1 / 4 : ℂ) • Matrix.single 0 1 1 ∧
    Cq (Matrix.single 1 0 1) = (1 / 4 : ℂ) • Matrix.single 1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [channel_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
