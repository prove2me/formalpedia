-- Prove2me | solution 1 for NotMicrocrypt.claim_lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:19.417152+00:00
-- url     : https://prove2.me/submissions/4095bd5f-4124-476e-80ce-26e504a96554

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

private lemma sign_pair_bound (x y u v w z : ℝ)
    (hu : u ^ 2 = (1 - x) / 4) (hv : v ^ 2 = (1 - y) / 4)
    (hw : w ^ 2 = (1 + x) / 4) (hz : z ^ 2 = (1 + y) / 4) :
    (x - y) ^ 2 / 8 ≤ (u - v) ^ 2 + (w - z) ^ 2 := by
  have hsum : (u + v) ^ 2 + (w + z) ^ 2 ≤ 2 := by
    linarith only [hu, hv, hw, hz, sq_nonneg (u - v), sq_nonneg (w - z)]
  have hdiff : (x - y) / 2 = (w - z) * (w + z) - (u - v) * (u + v) := by
    linarith only [hu, hv, hw, hz]
  have h : ((x - y) / 2) ^ 2 ≤ ((u - v) ^ 2 + (w - z) ^ 2) * 2 := by
    rw [hdiff]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum
      (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (w - z))))
    linarith only [sq_nonneg ((u - v) * (w + z) + (w - z) * (u + v))]
  linarith only [h]

private lemma phase_bound (ϑ ω : ℝ) (a : Bool) :
    (Real.cos (ϑ + alphaOf a) - Real.cos (ω + alphaOf a)) ^ 2 / 8 ≤
      ∑ s : Bool, (Real.sqrt (Qang ϑ (a, s)) - Real.sqrt (Qang ω (a, s))) ^ 2 := by
  rw [Fintype.sum_bool]
  simp only [Qang, sigmaOf, if_true, Bool.false_eq_true, if_false, neg_one_mul,
    one_mul, ← sub_eq_add_neg]
  apply sign_pair_bound
  · exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num))
  · exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num))
  · exact Real.sq_sqrt (div_nonneg (by linarith [Real.neg_one_le_cos (ϑ + alphaOf a)])
      (by norm_num))
  · exact Real.sq_sqrt (div_nonneg (by linarith [Real.neg_one_le_cos (ω + alphaOf a)])
      (by norm_num))

theorem solution (ϑ ω : ℝ) :
    hell (Qang ϑ) (Qang ω) ^ 2 ≥ (1 - Real.cos (ϑ - ω)) / 4 := by
  rw [hell, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type, Fintype.sum_bool]
  refine le_trans ?_ (add_le_add (phase_bound ϑ ω true) (phase_bound ϑ ω false))
  simp only [alphaOf, if_true, Bool.false_eq_true, if_false, add_zero,
    Real.cos_add_pi_div_two, Real.cos_sub]
  linarith only [Real.sin_sq_add_cos_sq ϑ, Real.sin_sq_add_cos_sq ω]
