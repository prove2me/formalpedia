-- Prove2me | solution 1 for RotationLadder.Protocol.resource_clifford
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T21:58:42.844915+00:00
-- url     : https://prove2.me/submissions/b8dc8b29-7b56-48df-9c88-1c06258f1f7e

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_27.hex_b8.Def_RotationLadder_Protocol_angle
import Definitions.hex_60.hex_f6.Def_RotationLadder_Protocol_ketH
import Definitions.hex_29.hex_f5.Def_RotationLadder_Protocol_ketZ

namespace RotationLadderClifford

open RotationLadder.Protocol

lemma xhs_apply (θ : ℝ) :
    QAlgorithms.act (QAlgorithms.pauliX * QAlgorithms.hadamard * QAlgorithms.phaseS)
        (WithLp.toLp 2 fun q => if q then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • ketZ (2 * θ) := by
  ext b
  cases b <;>
    simp [QAlgorithms.act, QAlgorithms.pauliX, QAlgorithms.hadamard, QAlgorithms.phaseS, ketZ,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal]
  · rw [show -(Complex.I * (θ:ℂ)) = (-(θ:ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring
  · rw [mul_left_comm, ← Complex.exp_add,
      show -(Complex.I * (θ:ℂ)) + Complex.I * (2 * θ) = (θ:ℂ) * Complex.I by ring,
      Complex.exp_mul_I]; ring

lemma hshx_apply (θ : ℝ) :
    QAlgorithms.act
        (QAlgorithms.hadamard * QAlgorithms.phaseS * QAlgorithms.hadamard * QAlgorithms.pauliX)
        (WithLp.toLp 2 fun q => if q then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) =
      Complex.exp (Complex.I * ((θ - Real.pi / 4 : ℝ) : ℂ)) • ketZ (Real.pi / 2 - 2 * θ) := by
  ext b
  cases b <;>
    simp [QAlgorithms.act, QAlgorithms.pauliX, QAlgorithms.hadamard, QAlgorithms.phaseS, ketZ,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal]
  · rw [show Complex.I * ((θ:ℂ) - (Real.pi:ℂ) / 4) = (θ:ℂ) * Complex.I +
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos (-(Real.pi / 4)), ← Complex.ofReal_sin (-(Real.pi / 4)),
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have hr : ((√2:ℝ):ℂ) * ((√2:ℝ):ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hr0 : ((√2:ℝ):ℂ) ≠ 0 := by norm_num
    field_simp
    linear_combination (-Complex.I * Complex.sin θ + Complex.I * Complex.cos θ - Complex.sin θ - Complex.cos θ) * hr +
      (Complex.sin θ * ((√2:ℝ):ℂ) ^ 2) * Complex.I_sq
  · rw [mul_left_comm, ← Complex.exp_add,
      show Complex.I * ((θ:ℂ) - (Real.pi:ℂ) / 4) + Complex.I * ((Real.pi:ℂ) / 2 - 2 * θ) =
        (-(θ:ℂ)) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos (Real.pi / 4), ← Complex.ofReal_sin (Real.pi / 4),
      Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.cos_neg, Complex.sin_neg]
    push_cast
    have hr : ((√2:ℝ):ℂ) * ((√2:ℝ):ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hr0 : ((√2:ℝ):ℂ) ≠ 0 := by norm_num
    field_simp
    linear_combination (Complex.I * Complex.sin θ - Complex.I * Complex.cos θ - Complex.sin θ - Complex.cos θ) * hr +
      (Complex.sin θ * ((√2:ℝ):ℂ) ^ 2) * Complex.I_sq

lemma theta_zero : theta 0 = Real.pi / 8 := by
  unfold theta
  rw [zero_add, zpow_one, Real.arctan_tan] <;> linarith [Real.pi_pos]

end RotationLadderClifford

open RotationLadder.Protocol RotationLadderClifford in
theorem solution :
    (∀ i : ℕ, ∃ γ : ℝ,
      QAlgorithms.act (QAlgorithms.pauliX * QAlgorithms.hadamard * QAlgorithms.phaseS) (ketH i) =
        Complex.exp (Complex.I * (γ : ℂ)) • ketZ (angle i)) ∧
    (∀ i : ℕ, ∃ γ : ℝ,
      QAlgorithms.act
          (QAlgorithms.hadamard * QAlgorithms.phaseS * QAlgorithms.hadamard * QAlgorithms.pauliX)
          (ketH i) =
        Complex.exp (Complex.I * (γ : ℂ)) • ketZ (Real.pi / 2 - angle i)) ∧
    (∃ γ : ℝ,
      QAlgorithms.act
          (QAlgorithms.hadamard * QAlgorithms.phaseS * QAlgorithms.hadamard * QAlgorithms.pauliX)
          (ketH 0) =
        Complex.exp (Complex.I * (γ : ℂ)) • ketZ (Real.pi / 4)) := by
  refine ⟨fun i => ⟨-theta i, xhs_apply (theta i)⟩,
    fun i => ⟨theta i - Real.pi / 4, hshx_apply (theta i)⟩, ⟨Real.pi / 8 - Real.pi / 4, ?_⟩⟩
  have h := hshx_apply (theta 0)
  rw [theta_zero, show Real.pi / 2 - 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
  have hk : ketH 0 = WithLp.toLp 2 fun q =>
      if q then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ) := by
    simp [ketH, theta_zero]
  rw [hk]
  exact h
