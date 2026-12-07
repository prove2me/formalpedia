-- Prove2me | solution 1 for FowlerLSQC.Canonical.O2_special_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:33:21.754482+00:00
-- url     : https://prove2.me/submissions/630cd5ff-e27c-4dbf-8dd9-6e6c53adc3b9

import Mathlib
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ

open scoped Matrix
open FowlerLSQC.Canonical

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq]

private def boolProdEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma det_magicQ_conj (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicQᴴ * A * magicQ).det = A.det := by
  let Q' : Matrix (Fin 4) (Fin 4) ℂ := magicQ.submatrix boolProdEquivFin4.symm id
  let A' : Matrix (Fin 4) (Fin 4) ℂ := A.reindex boolProdEquivFin4 boolProdEquivFin4
  have hmul : magicQᴴ * A * magicQ = Q'ᴴ * A' * Q' := by
    ext i j
    simp only [Q', A', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, id_eq]
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
  have hQ' : Q'ᴴ * Q' = 1 := by
    ext i j
    have h := congrFun (congrFun magicQ_conjTranspose_mul i) j
    simp only [Q', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp boolProdEquivFin4.symm] at h
    exact h
  rw [hmul, Matrix.det_mul, Matrix.det_mul, mul_comm (Q'ᴴ.det * A'.det), ← mul_assoc,
    mul_comm Q'.det, ← Matrix.det_mul, hQ', Matrix.det_one, one_mul]
  exact Matrix.det_reindex_self boolProdEquivFin4 A

private lemma map_ofReal_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map (fun x : ℝ => (x : ℂ)) =
      A.map (fun x : ℝ => (x : ℂ)) * B.map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ)).map (fun x : ℝ => (x : ℂ)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Aᵀ.map (fun x : ℝ => (x : ℂ)) = (A.map (fun x : ℝ => (x : ℂ)))ᵀ := rfl

private lemma map_ofReal_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (A.map (fun x : ℝ => (x : ℂ)))ᴴ = (A.map (fun x : ℝ => (x : ℂ)))ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem solution
    (GS : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hGS : GS ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ)
    (O1t : Matrix (Fin 4) (Fin 4) ℝ) (hO1t : O1t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (eps : Fin 4 → ℝ) (hsum : ∑ k, eps k = 0)
    (hdiag : (magicQᴴ * GS * magicQ)ᵀ * (magicQᴴ * GS * magicQ) =
      (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ *
        Matrix.diagonal (fun k => Complex.exp (2 * (eps k : ℂ) * Complex.I)) *
        O1t.map (fun x : ℝ => (x : ℂ))) :
    ∃ O2t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      O2t.map (fun x : ℝ => (x : ℂ)) =
        (magicQᴴ * GS * magicQ) * (O1t.map (fun x : ℝ => (x : ℂ)))ᵀ *
          (Matrix.diagonal (fun k => Complex.exp ((eps k : ℂ) * Complex.I))).map (starRingEnd ℂ) ∧
      magicQᴴ * GS * magicQ =
        O2t.map (fun x : ℝ => (x : ℂ)) *
          Matrix.diagonal (fun k => Complex.exp ((eps k : ℂ) * Complex.I)) *
          O1t.map (fun x : ℝ => (x : ℂ)) := by
  set U : Matrix (Fin 4) (Fin 4) ℂ := magicQᴴ * GS * magicQ
  set O1 : Matrix (Fin 4) (Fin 4) ℂ := O1t.map (fun x : ℝ => (x : ℂ))
  set D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun k => Complex.exp ((eps k : ℂ) * Complex.I))
  set Dstar : Matrix (Fin 4) (Fin 4) ℂ := D.map (starRingEnd ℂ)
  set W : Matrix (Fin 4) (Fin 4) ℂ := U * O1ᵀ * Dstar
  have hGS_unit : GS ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := hGS.1
  have hGS_det : GS.det = 1 := hGS.2
  have hGS_mul : GS * GSᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hGS_unit
  have hGS_hmul : GSᴴ * GS = 1 := Matrix.mem_unitaryGroup_iff'.mp hGS_unit
  have hU_mul : U * Uᴴ = 1 := by
    calc U * Uᴴ = magicQᴴ * GS * (magicQ * magicQᴴ) * GSᴴ * magicQ := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = magicQᴴ * (GS * GSᴴ) * magicQ := by
          simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by simp [hGS_mul, magicQ_conjTranspose_mul]
  have hU_hmul : Uᴴ * U = 1 := by
    calc Uᴴ * U = magicQᴴ * GSᴴ * (magicQ * magicQᴴ) * GS * magicQ := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = magicQᴴ * (GSᴴ * GS) * magicQ := by
          simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by simp [hGS_hmul, magicQ_conjTranspose_mul]
  have hU_det : U.det = 1 := by
    rw [show U = magicQᴴ * GS * magicQ from rfl, det_magicQ_conj, hGS_det]
  have hO1t_mul : O1t * O1tᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hO1t.1
  have hO1t_tmul : O1tᵀ * O1t = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hO1t.1
  have hO1_mul : O1 * O1ᵀ = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hO1t_mul, map_ofReal_one]
  have hO1_tmul : O1ᵀ * O1 = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hO1t_tmul, map_ofReal_one]
  have hO1_det : O1.det = 1 := by
    have h := (RingHom.map_det Complex.ofRealHom O1t).symm
    have h' : O1.det = Complex.ofRealHom O1t.det := h
    have hO1t_det : O1t.det = 1 := hO1t.2
    rw [h', hO1t_det]
    simp
  have hDstar_eq : Dstar = Matrix.diagonal (fun k => Complex.exp (-((eps k : ℂ) * Complex.I))) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Dstar, D, Matrix.map_apply, Matrix.diagonal_apply_eq]
      rw [← Complex.exp_conj]
      simp
    · simp [Dstar, D, h]
  have hDstar_mul_D : Dstar * D = 1 := by
    rw [hDstar_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [← Complex.exp_add]
    · simp [h]
  have hD_mul_Dstar : D * Dstar = 1 := by
    rw [hDstar_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [← Complex.exp_add]
    · simp [h]
  have hDstar_H : Dstarᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Dstar, D, Matrix.conjTranspose_apply]
    · simp [Dstar, D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDstar_T : Dstarᵀ = Dstar := by
    rw [hDstar_eq]; exact Matrix.diagonal_transpose _
  have hW_mul_H : W * Wᴴ = 1 := by
    have hO1TH : (O1ᵀ)ᴴ = O1 := by
      rw [← map_ofReal_transpose, map_ofReal_conjTranspose, map_ofReal_transpose,
        Matrix.transpose_transpose]
    calc W * Wᴴ = U * O1ᵀ * (Dstar * Dstarᴴ) * (O1ᵀ)ᴴ * Uᴴ := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (O1ᵀ * O1) * Uᴴ := by
          rw [hDstar_H, hDstar_mul_D, hO1TH]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hO1_tmul]; simp [hU_mul]
  have hW_tmul : Wᵀ * W = 1 := by
    have hD2 : Dstar * Matrix.diagonal (fun k => Complex.exp (2 * (eps k : ℂ) * Complex.I)) * Dstar = 1 := by
      rw [hDstar_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.exp_add]
        have : -((eps i : ℂ) * Complex.I) + 2 * (eps i : ℂ) * Complex.I +
            -((eps i : ℂ) * Complex.I) = 0 := by ring
        rw [this, Complex.exp_zero]
      · simp [h]
    calc Wᵀ * W = Dstarᵀ * O1 * (Uᵀ * U) * O1ᵀ * Dstar := by
          simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Dstar * (O1 * O1ᵀ) * Matrix.diagonal (fun k => Complex.exp (2 * (eps k : ℂ) * Complex.I)) *
            (O1 * O1ᵀ) * Dstar := by
          rw [hDstar_T, hdiag]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hO1_mul]; simpa [Matrix.mul_assoc] using hD2
  have hW_T_eq_H : Wᵀ = Wᴴ := by
    calc Wᵀ = Wᵀ * (W * Wᴴ) := by rw [hW_mul_H, Matrix.mul_one]
      _ = (Wᵀ * W) * Wᴴ := (Matrix.mul_assoc Wᵀ W Wᴴ).symm
      _ = Wᴴ := by rw [hW_tmul, Matrix.one_mul]
  have hW_real : ∀ i j, (W i j).im = 0 := by
    intro i j
    have h := congrFun (congrFun hW_T_eq_H j) i
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply] at h
    have him := congrArg Complex.im h
    simp at him
    linarith
  let O2t : Matrix (Fin 4) (Fin 4) ℝ := W.map Complex.re
  have hO2_eq : O2t.map (fun x : ℝ => (x : ℂ)) = W := by
    ext i j
    exact Complex.ext (by simp [O2t]) (by simp [O2t, hW_real i j])
  have hO2_mul_T : O2t * O2tᵀ = 1 := by
    have h : (O2t * O2tᵀ).map (fun x : ℝ => (x : ℂ)) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).map (fun x : ℝ => (x : ℂ)) := by
      rw [map_ofReal_mul, map_ofReal_transpose, map_ofReal_one, hO2_eq, hW_T_eq_H, hW_mul_H]
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h i) j)
  have hO2_T_mul : O2tᵀ * O2t = 1 := by
    have h : (O2tᵀ * O2t).map (fun x : ℝ => (x : ℂ)) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).map (fun x : ℝ => (x : ℂ)) := by
      rw [map_ofReal_mul, map_ofReal_transpose, map_ofReal_one, hO2_eq, hW_tmul]
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h i) j)
  have hW_det : W.det = 1 := by
    have hDstar_det : Dstar.det = 1 := by
      rw [hDstar_eq, Matrix.det_diagonal, ← Complex.exp_sum]
      have h0 : (∑ k : Fin 4, -((eps k : ℂ) * Complex.I)) = 0 := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        have : (∑ k : Fin 4, (eps k : ℂ)) = 0 := by exact_mod_cast hsum
        rw [this]; simp
      rw [h0, Complex.exp_zero]
    rw [show W = U * O1ᵀ * Dstar from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hU_det, hO1_det, hDstar_det, mul_one, mul_one]
  have hO2_det : O2t.det = 1 := by
    apply Complex.ofReal_injective
    have h := (RingHom.map_det Complex.ofRealHom O2t).symm
    have h' : (O2t.map (fun x : ℝ => (x : ℂ))).det = ((O2t.det : ℝ) : ℂ) := h
    rw [← h', hO2_eq, hW_det]
    simp
  have hO2_mem : O2t ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine ⟨?_, hO2_det⟩
    show O2t ∈ Matrix.unitaryGroup (Fin 4) ℝ
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO2_mul_T
  refine ⟨O2t, hO2_mem, hO2_eq, ?_⟩
  rw [hO2_eq]
  calc U = U * (O1ᵀ * O1) := by rw [hO1_tmul, Matrix.mul_one]
    _ = U * O1ᵀ * (Dstar * D) * O1 := by rw [hDstar_mul_D]; simp [Matrix.mul_assoc]
    _ = W * D * O1 := by simp [W, Matrix.mul_assoc]
