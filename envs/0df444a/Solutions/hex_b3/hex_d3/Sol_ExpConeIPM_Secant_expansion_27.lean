-- Prove2me | solution 1 for ExpConeIPM.Secant.expansion_27
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:04:22.344508+00:00
-- url     : https://prove2.me/submissions/0ca2929b-4fad-40ed-9f29-5365b2927ac7

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

open ExpConeIPM.Secant
open Matrix

namespace P2M_b3d33663

lemma colInner_eq {n p : ℕ} (Y S : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    colInner Y S j = ((Yᵀ * S) *ᵥ unitVec j) ⬝ᵥ unitVec j := by
  unfold colInner
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
    dotProduct_comm]

lemma aux1 {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) (x : Fin p → ℝ) :
    vecMulVec (c • (A *ᵥ x)) (c • (A *ᵥ x)) * B =
      A * ((c * c) • vecMulVec x ((Aᵀ * B)ᵀ *ᵥ x)) := by
  rw [Matrix.mul_smul, Matrix.mul_vecMulVec, vecMulVec_mul, Matrix.smul_vecMul, smul_vecMulVec,
    vecMulVec_smul, smul_smul]
  congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_transpose]

lemma step_eq {n p : ℕ} (Y S : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (hM : (Yᵀ * S)ᵀ = Yᵀ * S) :
    (step j Y S).1 = Y * (1 - ((Real.sqrt (colInner Y S j))⁻¹ * (Real.sqrt (colInner Y S j))⁻¹) •
        vecMulVec (unitVec j) ((Yᵀ * S) *ᵥ unitVec j)) ∧
    (step j Y S).2 = S * (1 - ((Real.sqrt (colInner Y S j))⁻¹ * (Real.sqrt (colInner Y S j))⁻¹) •
        vecMulVec (unitVec j) ((Yᵀ * S) *ᵥ unitVec j)) := by
  simp only [step]
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_one, aux1, hM]
  · rw [Matrix.mul_sub, Matrix.mul_one, aux1, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma conj_eq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : Mᵀ = M) (α : ℝ) (e : Fin p → ℝ) :
    (1 - α • vecMulVec e (M *ᵥ e))ᵀ * M * (1 - α • vecMulVec e (M *ᵥ e)) =
      M - (2 * α - α * α * ((M *ᵥ e) ⬝ᵥ e)) • vecMulVec (M *ᵥ e) (M *ᵥ e) := by
  have h1 : e ᵥ* M = M *ᵥ e := by
    rw [← Matrix.mulVec_transpose, hM]
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, h1]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_vecMulVec,
    Matrix.smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  module

lemma inv_psd {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (h0 : (Y₀ᵀ * S₀).PosSemidef) :
    ∀ k : ℕ, ((Ys Y₀ S₀ k)ᵀ * Ss Y₀ S₀ k).PosSemidef := by
  intro k
  induction k with
  | zero => simpa [Ys, Ss, pair] using h0
  | succ k ih =>
    have hsym : ((Ys Y₀ S₀ k)ᵀ * Ss Y₀ S₀ k)ᵀ = (Ys Y₀ S₀ k)ᵀ * Ss Y₀ S₀ k := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact ih.1
    unfold Ys Ss
    rw [pair]
    split_ifs with hk
    · obtain ⟨h1, h2⟩ := step_eq (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) ⟨k, hk⟩ hsym
      unfold Ys Ss at h1 h2
      rw [h1, h2, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pair Y₀ S₀ k).2,
        ← Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial]
      exact ih.conjTranspose_mul_mul_same _
    · exact ih

end P2M_b3d33663

theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef)
    (j : Fin p) :
    (Ys Y₀ S₀ ((j : ℕ) + 1))ᵀ * Ss Y₀ S₀ ((j : ℕ) + 1) =
      (Ys Y₀ S₀ j)ᵀ * Ss Y₀ S₀ j -
        (colInner (Ys Y₀ S₀ j) (Ss Y₀ S₀ j) j)⁻¹ •
          vecMulVec (((Ys Y₀ S₀ j)ᵀ * Ss Y₀ S₀ j) *ᵥ unitVec j)
            (((Ys Y₀ S₀ j)ᵀ * Ss Y₀ S₀ j) *ᵥ unitVec j) := by
  have hpsd := P2M_b3d33663.inv_psd Y₀ S₀ hPD.posSemidef j
  have hY1 : Ys Y₀ S₀ ((j : ℕ) + 1) = (step j (Ys Y₀ S₀ j) (Ss Y₀ S₀ j)).1 := by
    unfold Ys; rw [pair, dif_pos j.isLt]; rfl
  have hS1 : Ss Y₀ S₀ ((j : ℕ) + 1) = (step j (Ys Y₀ S₀ j) (Ss Y₀ S₀ j)).2 := by
    unfold Ss; rw [pair, dif_pos j.isLt]; rfl
  rw [hY1, hS1]
  set Y := Ys Y₀ S₀ j with hY
  set S := Ss Y₀ S₀ j with hS
  have hsym : (Yᵀ * S)ᵀ = Yᵀ * S := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hpsd.1
  have hd : 0 ≤ colInner Y S j := by
    rw [P2M_b3d33663.colInner_eq, dotProduct_comm]
    have := hpsd.dotProduct_mulVec_nonneg (unitVec j)
    simpa using this
  obtain ⟨h1, h2⟩ := P2M_b3d33663.step_eq Y S j hsym
  rw [h1, h2, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, ← Matrix.mul_assoc,
    P2M_b3d33663.conj_eq _ hsym, ← P2M_b3d33663.colInner_eq]
  congr 2
  rw [← mul_inv, Real.mul_self_sqrt hd]
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h]; simp
  · field_simp; ring
