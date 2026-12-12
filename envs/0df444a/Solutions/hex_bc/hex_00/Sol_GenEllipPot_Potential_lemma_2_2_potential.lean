-- Prove2me | solution 1 for GenEllipPot.Potential.lemma_2_2_potential
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:36:24.090214+00:00
-- url     : https://prove2.me/submissions/52583304-190d-485a-a77c-0f9886eadfaf

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e1.hex_36.Def_GenEllipPot_Potential_Model

open Matrix GenEllipPot.Potential
open scoped MatrixOrder

private lemma det_one_add_ge_one {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosSemidef) : 1 ≤ (1 + Z).det := by
  let U := hZ.isHermitian.eigenvectorUnitary
  let D := diagonal hZ.isHermitian.eigenvalues
  let e := Unitary.conjStarAlgAut ℝ _ U
  have hZD : Z = e D := by
    simpa [e, U, D, Function.comp_def] using hZ.isHermitian.spectral_theorem
  rw [hZD, ← map_one e, ← map_add]
  change 1 ≤ (Unitary.conjStarAlgAut ℝ _ U (1 + D)).det
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_comm _ (det _), ← mul_assoc,
    ← det_mul, Unitary.coe_star_mul_self, det_one, one_mul]
  have hdiag : 1 + D = diagonal (fun i => 1 + hZ.isHermitian.eigenvalues i) := by
    rw [← diagonal_one, ← diagonal_add]
  rw [hdiag, det_diagonal]
  calc
    1 = ∏ _ : Fin d, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
      (fun i _ => le_add_of_nonneg_right (hZ.eigenvalues_nonneg i))

private lemma det_le_det_add_posSemidef {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) : A.det ≤ (A + C).det := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  have hBdet : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hdet := hA.det_pos
    rw [hB, det_mul, hzero, mul_zero] at hdet
    exact (lt_irrefl 0) hdet
  -- Normalize the positive semidefinite increment by the invertible Gram factor.
  let Z := B⁻¹ᴴ * C * B⁻¹
  have hZ : Z.PosSemidef := hC.conjTranspose_mul_mul_same _
  have hcancel : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBdet
  have hcancel' : Bᴴ * B⁻¹ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg Matrix.conjTranspose hcancel
  have hfactor : A + C = Bᴴ * (1 + Z) * B := by
    rw [mul_add, add_mul, mul_one, ← hB, add_right_inj]
    simp only [Z, ← Matrix.mul_assoc, hcancel', one_mul]
    rw [Matrix.mul_assoc, hcancel, mul_one]
  rw [hfactor, det_mul, det_mul, mul_right_comm, ← det_mul, ← hB]
  exact le_mul_of_one_le_right hA.det_pos.le (det_one_add_ge_one hZ)

private lemma self_dot_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dot_smul_one_sub_rank_one_posSemidef {d : ℕ} (v : Fin d → ℝ) :
    ((v ⬝ᵥ v) • (1 : Matrix (Fin d) (Fin d) ℝ) - vecMulVec v v).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_vecMulVec]
    simp
  · intro w
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      vecMulVec_mulVec, dotProduct_smul, dotProduct_smul]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) v w
    simp only [pow_two] at h
    rw [dotProduct_comm w v]
    change 0 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) * (v ⬝ᵥ w)
    exact sub_nonneg.mpr h

private lemma det_one_add_rank_one {d : ℕ} (w : Fin d → ℝ) :
    (1 + vecMulVec w w).det = 1 + w ⬝ᵥ w := by
  rw [vecMulVec_eq Unit]
  exact det_one_add_replicateCol_mul_replicateRow (ι := Unit) w w

theorem solution (d : ℕ)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (x : ℝ) (hx : 0 < x) (V : Fin d → ℝ) :
    let S' := S - (1 + V ⬝ᵥ (S *ᵥ V))⁻¹ •
      (S * Matrix.vecMulVec V V * S)
    Real.log (1 + V ⬝ᵥ (S *ᵥ V)) + potF S' x ≤
      potF S (x + V ⬝ᵥ V) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [star_eq_conjTranspose] at hB
  let W := B *ᵥ V
  let Q := vecMulVec W W
  let t := W ⬝ᵥ W
  let c := 1 + t
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (self_dot_nonneg W)
  let K := (1 : Matrix (Fin d) (Fin d) ℝ) + Q
  let L := (1 : Matrix (Fin d) (Fin d) ℝ) - c⁻¹ • Q
  have ht : V ⬝ᵥ (S *ᵥ V) = t := by
    rw [hB, ← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial,
      dotProduct_transpose_mulVec]
  have hQ : Q = B * vecMulVec V V * Bᴴ := by
    rw [mul_vecMulVec, vecMulVec_mul, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  have hKQ : K * Q = c • Q := by
    simp only [K, Q, c, t, add_mul, one_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      add_smul, one_smul]
  have hKL : K * L = 1 := by
    dsimp only [L]
    rw [mul_sub, mul_one, mul_smul_comm, hKQ, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
    simp [K]
  have hdetK : K.det = c := det_one_add_rank_one W
  let S' := S - (1 + V ⬝ᵥ (S *ᵥ V))⁻¹ • (S * vecMulVec V V * S)
  have hS' : S' = Bᴴ * L * B := by
    change S - (1 + V ⬝ᵥ (S *ᵥ V))⁻¹ • (S * vecMulVec V V * S) =
      Bᴴ * (1 - c⁻¹ • Q) * B
    rw [ht, hB, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, hQ]
    simp only [← Matrix.mul_assoc, c]
  let G := B * Bᴴ
  have hG : G.PosSemidef := posSemidef_self_mul_conjTranspose B
  have hQpos : Q.PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star W
  have hA : (K + x • G).PosDef :=
    (PosDef.one.add_posSemidef hQpos).add_posSemidef (hG.smul hx.le)
  -- Move the determinant to the Gram factor space, where K * L cancels.
  have hmul : K * (1 + L * (x • B) * Bᴴ) = K + x • G := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc K L, hKL, one_mul,
      smul_mul_assoc]
  have hdet : c * (1 + x • S').det = (K + x • G).det := by
    have hscaled : x • S' = Bᴴ * (L * (x • B)) := by
      rw [hS', Matrix.mul_assoc, ← mul_smul_comm, ← mul_smul_comm]
    rw [hscaled]
    calc
      _ = c * (1 + L * (x • B) * Bᴴ).det := by
        rw [det_one_add_mul_comm]
      _ = _ := by rw [← hdetK, ← det_mul, hmul]
  have hdet_pos : 0 < (1 + x • S').det := by
    have hpos : 0 < c * (1 + x • S').det := by
      rw [hdet]
      exact hA.det_pos
    exact pos_of_mul_pos_right hpos hc.le
  let C := B * ((V ⬝ᵥ V) • 1 - vecMulVec V V) * Bᴴ
  have hC : C.PosSemidef := (dot_smul_one_sub_rank_one_posSemidef V).mul_mul_conjTranspose_same B
  have hsum : K + x • G + C = 1 + (x + V ⬝ᵥ V) • G := by
    simp only [C, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      ← hQ, K, add_smul, G]
    abel
  have hdet_rhs : (1 + (x + V ⬝ᵥ V) • G).det = (1 + (x + V ⬝ᵥ V) • S).det := by
    dsimp only [G]
    rw [hB, ← smul_mul_assoc, det_one_add_mul_comm, mul_smul_comm]
  change Real.log (1 + V ⬝ᵥ (S *ᵥ V)) + potF S' x ≤ potF S (x + V ⬝ᵥ V)
  rw [ht]
  change Real.log c + Real.log (1 + x • S').det ≤ Real.log (1 + (x + V ⬝ᵥ V) • S).det
  rw [← Real.log_mul hc.ne' hdet_pos.ne', hdet]
  apply Real.log_le_log hA.det_pos
  rw [← hdet_rhs, ← hsum]
  exact det_le_det_add_posSemidef hA hC
