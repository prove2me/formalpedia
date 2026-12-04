-- Prove2me | solution 1 for DuanCV.Gauss.eq17_implies_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:37:56.010243+00:00
-- url     : https://prove2.me/submissions/74a2cac9-a7e4-429a-9c1c-96e7c89a6fd8

import Mathlib
import Definitions.hex_76.hex_35.Def_DuanCV_Gauss_standardFormII

open DuanCV.Gauss

lemma duancv_quad_nonneg (p q c a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : |c| ≤ Real.sqrt (p * q)) : 0 ≤ p * a ^ 2 + 2 * c * a * b + q * b ^ 2 := by
  have hc2 : c ^ 2 ≤ p * q := by
    have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rwa [sq_abs, Real.sq_sqrt (mul_nonneg hp hq)] at h
  rcases hp.lt_or_eq with hp' | hp'
  · have key : p * (p * a ^ 2 + 2 * c * a * b + q * b ^ 2) =
        (p * a + c * b) ^ 2 + (p * q - c ^ 2) * b ^ 2 := by ring
    have : 0 ≤ p * (p * a ^ 2 + 2 * c * a * b + q * b ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (p * a + c * b), sq_nonneg b]
    exact nonneg_of_mul_nonneg_right (by linarith) hp'
  · subst hp'
    have : c = 0 := by nlinarith [sq_nonneg c]
    subst this; nlinarith [sq_nonneg b]

theorem solution (n1 n2 m1 m2 c1 c2 : ℝ)
    (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (h1 : |c1| ≤ Real.sqrt ((n1 - 1) * (m1 - 1)))
    (h2 : |c2| ≤ Real.sqrt ((n2 - 1) * (m2 - 1))) :
    (standardFormII n1 n2 m1 m2 c1 c2 - 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [standardFormII]
  · have e1 := duancv_quad_nonneg (n1 - 1) (m1 - 1) c1 (x (0, 0)) (x (1, 0))
      (by linarith) (by linarith) h1
    have e2 := duancv_quad_nonneg (n2 - 1) (m2 - 1) c2 (x (0, 1)) (x (1, 1))
      (by linarith) (by linarith) h2
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, standardFormII,
      Matrix.one_apply]
    nlinarith [e1, e2]
