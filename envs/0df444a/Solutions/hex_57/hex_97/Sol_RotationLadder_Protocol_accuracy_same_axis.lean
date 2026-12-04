-- Prove2me | solution 1 for RotationLadder.Protocol.accuracy_same_axis
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:05:55.631248+00:00
-- url     : https://prove2.me/submissions/d6784220-f97f-4043-a6e1-85bab9ba7b2c

import Mathlib
import Definitions.hex_07.hex_37.Def_RotationLadder_Protocol_accuracy
import Definitions.hex_3a.hex_6a.Def_RotationLadder_Protocol_zRot

open scoped MatrixOrder ComplexOrder
open Matrix

namespace RotationLadderAcc

open RotationLadder.Protocol

/-- The off-diagonal Hermitian matrix with upper entry `w`. -/
noncomputable def offd (w : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then 0 else if i then star w else w

lemma offd_sq (w : ℂ) : (offd w)ᴴ * offd w = ((‖w‖ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
    ((‖w‖ : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
  ext i j
  cases i <;> cases j <;>
    simp [offd, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] <;>
    first | ring1 | (rw [Complex.conj_mul' w]; ring)

lemma traceNorm_offd (w : ℂ) : WildeQIT.traceNorm (offd w) = 2 * ‖w‖ := by
  unfold WildeQIT.traceNorm
  have hb : (0 : Matrix Bool Bool ℂ) ≤ (‖w‖ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [Matrix.nonneg_iff_posSemidef]
    have : (‖w‖ : ℂ) • (1 : Matrix Bool Bool ℂ) = (‖w‖ : ℝ) • (1 : Matrix Bool Bool ℂ) := by
      simp
    rw [this]
    exact Matrix.PosSemidef.one.smul (norm_nonneg w)
  rw [offd_sq, CFC.sqrt_unique rfl hb]
  simp [Matrix.trace]


lemma act_zRot_apply (α : ℝ) (ψ : EuclideanSpace ℂ Bool) (b : Bool) :
    QAlgorithms.act (zRot α) ψ b = (if b then Complex.exp (Complex.I * (α : ℂ)) else 1) * ψ b := by
  simp [QAlgorithms.act, zRot, Matrix.mulVec_diagonal]

lemma pure_diff (φ φ' : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    CommitOpen.Benign.pureState (QAlgorithms.act (zRot φ) ψ) -
      CommitOpen.Benign.pureState (QAlgorithms.act (zRot φ') ψ) =
      offd (ψ false * star (Complex.exp (Complex.I * (φ : ℂ)) * ψ true) -
        ψ false * star (Complex.exp (Complex.I * (φ' : ℂ)) * ψ true)) := by
  have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]; simp
  ext i j
  cases i <;> cases j <;> simp [offd, CommitOpen.Benign.pureState, act_zRot_apply]
  · ring
  · linear_combination (ψ true * (starRingEnd ℂ) (ψ true)) * (he φ - he φ')

lemma norm_exp_sub (φ φ' : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (φ' : ℂ))‖ =
      2 * |Real.sin ((φ - φ') / 2)| := by
  have h : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (φ' : ℂ)) =
      Complex.exp (Complex.I * (φ' : ℂ)) * (Complex.exp (Complex.I * ((φ - φ' : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp

lemma td_eq (φ φ' : ℝ) (ψ : EuclideanSpace ℂ Bool) :
    CommitOpen.Benign.traceDistance
      (CommitOpen.Benign.pureState (QAlgorithms.act (zRot φ) ψ))
      (CommitOpen.Benign.pureState (QAlgorithms.act (zRot φ') ψ)) =
      ‖ψ false‖ * ‖ψ true‖ * (2 * |Real.sin ((φ - φ') / 2)|) := by
  unfold CommitOpen.Benign.traceDistance
  have h : ∀ a c b : ℂ, star (a * b) - star (c * b) = star (a - c) * star b := fun a c b => by
    simp only [star_mul', star_sub]; ring
  rw [pure_diff, traceNorm_offd, ← norm_exp_sub, ← mul_sub, h, norm_mul, norm_mul, norm_star,
    norm_star]
  ring

lemma norm_sq_sum (ψ : EuclideanSpace ℂ Bool) : ‖ψ‖ ^ 2 = ‖ψ false‖ ^ 2 + ‖ψ true‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [add_comm]

lemma prod_le (ψ : EuclideanSpace ℂ Bool) (h : ‖ψ‖ = 1) : ‖ψ false‖ * ‖ψ true‖ * 2 ≤ 1 := by
  have := norm_sq_sum ψ
  rw [h] at this
  nlinarith [sq_nonneg (‖ψ false‖ - ‖ψ true‖)]

/-- The unit vector `(|0⟩ + |1⟩)/√2`. -/
noncomputable def plus : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma plus_apply (b : Bool) : ‖plus b‖ ^ 2 = 1 / 2 := by
  simp [plus, norm_inv]

lemma norm_plus : ‖plus‖ = 1 := by
  have h := norm_sq_sum plus
  rw [plus_apply, plus_apply] at h
  have h1 : ‖plus‖ ^ 2 = 1 ^ 2 := by rw [h]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num)).mp h1

theorem main (φ φ' : ℝ) :
    accuracy (zRot φ) (zRot φ') = |Real.sin ((φ - φ') / 2)| := by
  unfold accuracy
  simp only [td_eq]
  have : Nonempty {ψ : EuclideanSpace ℂ Bool // ‖ψ‖ = 1} := ⟨⟨plus, norm_plus⟩⟩
  have hs := abs_nonneg (Real.sin ((φ - φ') / 2))
  have hle : ∀ ψ : {ψ : EuclideanSpace ℂ Bool // ‖ψ‖ = 1},
      ‖ψ.1 false‖ * ‖ψ.1 true‖ * (2 * |Real.sin ((φ - φ') / 2)|) ≤
        |Real.sin ((φ - φ') / 2)| := fun ψ => by
    have := prod_le ψ.1 ψ.2
    nlinarith
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hle⟩
    ⟨plus, norm_plus⟩ (le_of_eq ?_))
  have h0 : ‖plus false‖ * ‖plus true‖ = 1 / 2 := by
    have a := plus_apply false
    have b := plus_apply true
    have : ‖plus false‖ = ‖plus true‖ := by simp [plus]
    rw [this] at a ⊢
    nlinarith
  simp only
  rw [h0]; ring

end RotationLadderAcc

theorem solution (φ φ' : ℝ) :
    RotationLadder.Protocol.accuracy (RotationLadder.Protocol.zRot φ)
      (RotationLadder.Protocol.zRot φ') = |Real.sin ((φ - φ') / 2)| :=
  RotationLadderAcc.main φ φ'
