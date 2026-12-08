-- Prove2me | solution 1 for OpCharQT.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:13:02.629692+00:00
-- url     : https://prove2.me/submissions/98c247d7-9181-4a7a-88bf-31883e5668dd

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_4c.hex_05.Def_OpCharQT_QubitRealization

open Matrix Complex

namespace OpCharQT

lemma oq_reduce (θ : ℝ) (r : Fin 3) (μ : Z22) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitExpect θ r μ X Y = (1 / 8 : ℂ) * ∑ a : Fin 2, ∑ a' : Fin 2, ∑ c : Fin 2, ∑ c' : Fin 2,
      X a a' * (sigmaMu μ * (xi θ r)ᴴ) a c * Y c c' * star ((sigmaMu μ * (xi θ r)ᴴ) a' c') := by
  unfold qubitExpect erwinVec bell
  generalize sigmaMu μ * (xi θ r)ᴴ = W
  have hk : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 = 1 / 8 := by
    have : (Real.sqrt 2) ^ 6 = 8 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
        _ = 8 := by rw [h2]; norm_num
    rw [← Complex.ofReal_pow, inv_pow, this]; norm_num
  simp only [Fin.sum_univ_two, Fin.isValue, if_true, Fin.reduceEq, if_false, mul_zero, zero_mul,
    add_zero, zero_add, star_mul', star_add, Complex.star_def, Complex.conj_ofReal, map_zero]
  generalize (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = k at hk ⊢
  rw [← hk]
  ring

lemma oq_trig (θ : ℝ) : Real.cos θ = Real.cos (θ/2) ^ 2 - Real.sin (θ/2) ^ 2 ∧
    Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) := by
  have := Real.cos_sq_add_sin_sq (θ/2)
  constructor
  · rw [show θ = 2 * (θ/2) by ring, Real.cos_two_mul]; simp only [show 2 * (θ/2) / 2 = θ/2 by ring]; linarith
  · rw [show θ = 2 * (θ/2) by ring, Real.sin_two_mul]; simp only [show 2 * (θ/2) / 2 = θ/2 by ring]

lemma oq_re2 (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
lemma oq_im2 (x : ℝ) : ((x : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
lemma oq_v1 : (1 : ZMod 2).val = 1 := rfl
lemma oq_s00 : sigmaMu (0, 0) = 1 := by unfold sigmaMu; rw [if_pos rfl]
lemma oq_s01 : sigmaMu (0, 1) = sigmaX := by
  unfold sigmaMu; rw [if_neg (by decide), if_pos rfl]
lemma oq_s10 : sigmaMu (1, 0) = sigmaY := by
  unfold sigmaMu; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
lemma oq_s11 : sigmaMu (1, 1) = sigmaZ := by
  unfold sigmaMu; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
lemma oq_o0 : qubitObs 0 = sigmaX := rfl
lemma oq_o1 : qubitObs 1 = sigmaY := rfl
lemma oq_o2 : qubitObs 2 = sigmaZ := rfl
lemma oq_o3 : qubitObs 3 = 1 := rfl
lemma oq_f3 (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
lemma oq_f4 (ν : Fin 4) : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
lemma oq_mu (μ : Z22) : μ = (0, 0) ∨ μ = (0, 1) ∨ μ = (1, 0) ∨ μ = (1, 1) := by
  obtain ⟨a, b⟩ := μ; fin_cases a <;> fin_cases b <;> decide

set_option maxHeartbeats 2000000 in
theorem oq_eq_1 (θ : ℝ) (r : Fin 3) (μ : Z22) (ν α : Fin 4) :
    qubitExpect θ r μ (qubitObs ν) (qubitObs α) = (((1 / 4 : ℝ) * C θ r μ ν α : ℝ) : ℂ) := by
  rw [oq_reduce]
  obtain ⟨hc, hs⟩ := oq_trig θ
  have hcs := Real.cos_sq_add_sin_sq (θ/2)
  simp only [C, K, M, Rz, Rx, M0, xi, hc, hs]
  generalize Real.cos (θ/2) = c at hcs ⊢
  generalize Real.sin (θ/2) = s at hcs ⊢
  rcases oq_mu μ with rfl | rfl | rfl | rfl <;>
  simp only [oq_s00, oq_s01, oq_s10, oq_s11] <;>
  rcases oq_f3 r with rfl | rfl | rfl <;> rcases oq_f4 ν with rfl | rfl | rfl | rfl <;>
  rcases oq_f4 α with rfl | rfl | rfl | rfl <;>
  · simp [blockR, k01, k10, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
      Fin.sum_univ_two, oq_o0, oq_o1, oq_o2, oq_o3, sigmaX, sigmaY, sigmaZ, Matrix.conjTranspose_apply, oq_v1]
    all_goals apply Complex.ext <;> simp [oq_re2, oq_im2] <;>
      first | ring1 | linear_combination (1/4 : ℝ) * hcs | linear_combination (-1/4 : ℝ) * hcs

end OpCharQT

theorem solution (θ : ℝ) (r : Fin 3) (μ : OpCharQT.Z22) (ν α : Fin 4) :
    OpCharQT.qubitExpect θ r μ (OpCharQT.qubitObs ν) (OpCharQT.qubitObs α) =
      (((1 / 4 : ℝ) * OpCharQT.C θ r μ ν α : ℝ) : ℂ) :=
  OpCharQT.oq_eq_1 θ r μ ν α
