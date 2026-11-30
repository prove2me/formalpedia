-- Prove2me | solution 1 for Kall1976.volume_det_affine_submatrix_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:45.47644+00:00
-- url     : https://prove2.me/submissions/462f75d6-4536-4f3a-a1cf-c0abdc6774b2

import Theorems.hex_86.hex_71.Thm_MeasureTheory_volume_setOf_mvPolynomial_eval_eq_zero

open MeasureTheory Matrix

theorem solution {r m n : ℕ}
    (F : (Fin r → ℝ) →ᵃ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (τ : Fin m → Fin n) (t₀ : Fin r → ℝ) (h₀ : ((F t₀).submatrix id τ).det ≠ 0) :
    volume {t : Fin r → ℝ | ((F t).submatrix id τ).det = 0} = 0 := by
  classical
  set L : Fin r → Matrix (Fin m) (Fin n) ℝ :=
    fun k => F.linear (fun j => if k = j then 1 else 0) with hL
  have hF : ∀ t, F t = F 0 + ∑ k, t k • L k := by
    intro t
    have := congrFun F.decomp t
    rw [this, Pi.add_apply, add_comm, LinearMap.pi_apply_eq_sum_univ F.linear t]
  set M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin r) ℝ) :=
    fun i j => MvPolynomial.C (F 0 i (τ j)) +
      ∑ k, MvPolynomial.C (L k i (τ j)) * MvPolynomial.X k with hM
  have heval : ∀ t, MvPolynomial.eval t M.det = ((F t).submatrix id τ).det := by
    intro t
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval t (M i j) = _
    simp only [hM, hF t, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, submatrix_apply, id]
    simp [mul_comm]
  have hP : M.det ≠ 0 := by
    intro h
    apply h₀
    rw [← heval t₀, h, map_zero]
  have := MeasureTheory.volume_setOf_mvPolynomial_eval_eq_zero M.det hP
  simpa [heval] using this

