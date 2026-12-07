-- Prove2me | solution 1 for CliffordHierTest.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:59:32.900863+00:00
-- url     : https://prove2.me/submissions/e866da0c-b778-4b52-a0a6-f043a6ef9616

import Mathlib
import Definitions.hex_ba.hex_81.Def_CliffordHierTest_Hierarchy

open scoped Matrix

open QAlgorithms.Papers.Independent.Extend50.P30 CliffordHierTest

theorem solution (d n : ℕ) [Fact (Nat.Prime d)] (U V : QuditUnitary d n) :
    IsLeast ((fun θ : ℝ => frobNorm ((U : QuditOperator d n) -
        Complex.exp (θ * Complex.I) • (V : QuditOperator d n)) ^ 2) '' Set.Ico 0 (2 * Real.pi))
      (2 - 2 * ‖hsInner (U : QuditOperator d n) (V : QuditOperator d n)‖) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime d).ne_zero
  have hunit : ∀ W : QuditUnitary d n, hsInner (W : QuditOperator d n) W = 1 := by
    intro W
    unfold hsInner
    rw [show (W : QuditOperator d n)ᴴ * W = 1 from Matrix.mem_unitaryGroup_iff'.mp W.2]
    simp [Matrix.trace_one, hd]
  have hconj : hsInner (V : QuditOperator d n) U =
      starRingEnd ℂ (hsInner (U : QuditOperator d n) V) := by
    unfold hsInner
    rw [show (V : QuditOperator d n)ᴴ * (U : QuditOperator d n) = ((U : QuditOperator d n)ᴴ * (V : QuditOperator d n))ᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], Matrix.trace_conjTranspose]
    simp
  have hnn : ∀ M : QuditOperator d n, 0 ≤ (hsInner M M).re := by
    intro M
    unfold hsInner
    have hr : ((d : ℂ) ^ n)⁻¹ = (((d : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [hr, Complex.re_ofReal_mul]
    refine mul_nonneg (by positivity) ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp [Complex.normSq_nonneg]
  set z := hsInner (U : QuditOperator d n) V with hz
  have key : ∀ θ : ℝ, frobNorm ((U : QuditOperator d n) -
      Complex.exp (θ * Complex.I) • (V : QuditOperator d n)) ^ 2 =
      2 - 2 * (Complex.exp (θ * Complex.I) * z).re := by
    intro θ
    set c := Complex.exp (θ * Complex.I)
    have hc : starRingEnd ℂ c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]; simp
    have hexp : hsInner ((U : QuditOperator d n) - c • (V : QuditOperator d n))
        ((U : QuditOperator d n) - c • (V : QuditOperator d n)) =
        hsInner (U : QuditOperator d n) U - c * z - starRingEnd ℂ c * hsInner (V : QuditOperator d n) U
          + starRingEnd ℂ c * c * hsInner (V : QuditOperator d n) V := by
      simp only [hz, hsInner, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def]
      ring
    unfold frobNorm
    rw [Real.sq_sqrt (hnn _), hexp, hunit, hunit, hconj, hc]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, mul_one, ← map_mul,
      Complex.conj_re]
    ring
  refine ⟨?_, ?_⟩
  · have hpi := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    refine ⟨if Complex.arg z ≤ 0 then -Complex.arg z else 2 * Real.pi - Complex.arg z, ?_, ?_⟩
    · split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith
    · have hc : Complex.exp ((if Complex.arg z ≤ 0 then -Complex.arg z
          else 2 * Real.pi - Complex.arg z : ℝ) * Complex.I) =
          Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
        split_ifs
        · push_cast; ring_nf
        · push_cast
          rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, neg_mul, Complex.exp_neg]
          ring
      have hzz : Complex.exp (-(Complex.arg z : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
        calc _ = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) *
              ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
                rw [Complex.norm_mul_exp_arg_mul_I]
          _ = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z : ℂ) * Complex.I +
              (Complex.arg z : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
          _ = (‖z‖ : ℂ) := by simp
      simp only
      rw [key, hc, hzz]
      simp
  · rintro _ ⟨θ, -, rfl⟩
    simp only
    rw [key]
    have := Complex.re_le_norm (Complex.exp (θ * Complex.I) * z)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at this
    linarith
