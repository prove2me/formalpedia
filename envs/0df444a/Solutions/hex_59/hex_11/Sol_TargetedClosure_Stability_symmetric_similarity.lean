-- Prove2me | solution 1 for TargetedClosure.Stability.symmetric_similarity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:22:11.853366+00:00
-- url     : https://prove2.me/submissions/9941e1b7-509d-4717-acdc-f113832f807e

import Mathlib
import Definitions.hex_bc.hex_a3.Def_TargetedClosure_Stability_Model

set_option autoImplicit false
open Matrix

open TargetedClosure.Stability

theorem solution {n : ℕ} (P : Params n) (hP : P.Standing)
    (x : Fin n → ℝ) (hx : IsActivity x) :
    Fbar P x = Nhat P * Tmat P * Xmat x * Lam P * (Tmat P).transpose ∧
    Nsqrtinv P * (Nhat P * Tmat P * Xmat x * Lam P * (Tmat P).transpose) * Nsqrt P =
      Nsqrt P * Tmat P * Xmat x * Lam P * (Tmat P).transpose * Nsqrt P ∧
    (Nsqrt P * Tmat P * Xmat x * Lam P * (Tmat P).transpose * Nsqrt P).IsSymm ∧
    spectrum ℂ ((Fbar P x).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((Nsqrt P * Tmat P * Xmat x * Lam P *
        (Tmat P).transpose * Nsqrt P).map (algebraMap ℝ ℂ)) ∧
    lam1 (Fbar P x) =
      lam1 (Nsqrt P * Tmat P * Xmat x * Lam P * (Tmat P).transpose * Nsqrt P) := by
  let A := Tmat P * (Xmat x * Lam P) * (Tmat P).transpose
  let D := Nsqrt P
  let E := Nsqrtinv P
  let S := D * A * D
  have hn (i : Fin n) : Real.sqrt (P.N i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hP.1 i))
  have hFA : Fbar P x = Nhat P * A := by
    ext i j
    change P.N i * (∑ k, P.tau i k * x k * (P.tau j k / mixMass P k)) =
      (diagonal P.N * (Tmat P * (Xmat x * Lam P) * (Tmat P).transpose)) i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Xmat, Lam, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal,
      Matrix.transpose_apply, Tmat, div_eq_mul_inv, one_mul]
    ring
  have hDE : D * E = 1 := by
    simp only [D, E, Nsqrt, Nsqrtinv, Matrix.diagonal_mul_diagonal, one_div]
    rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact mul_inv_cancel₀ (hn i)
  have hED : E * D = 1 := by
    simp only [D, E, Nsqrt, Nsqrtinv, Matrix.diagonal_mul_diagonal, one_div]
    rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact inv_mul_cancel₀ (hn i)
  have hEN : E * Nhat P = D := by
    simp only [E, D, Nhat, Nsqrt, Nsqrtinv, Matrix.diagonal_mul_diagonal, one_div]
    apply congrArg Matrix.diagonal
    funext i
    calc
      _ = (Real.sqrt (P.N i))⁻¹ * (Real.sqrt (P.N i)) ^ 2 :=
        congrArg (fun r => (Real.sqrt (P.N i))⁻¹ * r) (Real.sq_sqrt (hP.1 i).le).symm
      _ = _ := by field_simp [hn i]
  have hConj₀ : E * (Nhat P * A) * D = S := by
    rw [← mul_assoc E (Nhat P) A, hEN]
  have hConj : E * Fbar P x * D = S := by rw [hFA, hConj₀]
  have hDt : D.transpose = D := by simp only [D, Nsqrt, Matrix.diagonal_transpose]
  have hXL : (Xmat x * Lam P).transpose = Xmat x * Lam P := by
    simp only [Xmat, Lam, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  have hAt : A.transpose = A := by
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hXL]
    simp only [mul_assoc]
  have hSymm : S.IsSymm := by
    change S.transpose = S
    simp only [S, Matrix.transpose_mul, hDt, hAt, mul_assoc]
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨D.map (algebraMap ℝ ℂ), E.map (algebraMap ℝ ℂ),
      by rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), hDE]; simp,
      by rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), hED]; simp⟩
  have hSpec : spectrum ℂ ((Fbar P x).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (S.map (algebraMap ℝ ℂ)) := by
    rw [← hConj]
    simp only [Matrix.map_mul]
    exact (spectrum.units_conjugate' (R := ℂ)
      (a := (Fbar P x).map (algebraMap ℝ ℂ)) (u := u)).symm
  have hLam : lam1 (Fbar P x) = lam1 S := by
    unfold lam1 spectralRadius
    rw [hSpec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [A, mul_assoc] using hFA
  · simpa only [D, E, A, S, mul_assoc] using hConj₀
  · simpa only [D, A, S, mul_assoc] using hSymm
  · simpa only [D, A, S, mul_assoc] using hSpec
  · simpa only [D, A, S, mul_assoc] using hLam

