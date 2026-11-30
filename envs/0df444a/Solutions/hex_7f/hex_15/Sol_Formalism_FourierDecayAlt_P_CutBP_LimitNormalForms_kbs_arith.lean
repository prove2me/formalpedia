-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.kbs_arith
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T12:49:08.947014+00:00
-- url     : https://prove2.me/submissions/b20e856e-1b8e-4bef-ab21-b67507c098d6

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum


set_option autoImplicit false

theorem solution (R n N o A : ℝ) (hR : 0 ≤ R) (hn : 1 ≤ n) (hN : 0 ≤ N) (ho : o ≤ N * n)
    (hA : 18 * (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) ≤ A) : 12 * (R + 1) * n ^ 2 + 6 * R * o + 0 ≤ A := by
  have hx0 : 0 ≤ R + 1 := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hx4 : 0 ≤ (R + 1) ^ 4 := pow_nonneg hx0 4
  have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn0 3
  have hxpow : (R + 1) ≤ (R + 1) ^ 4 := by
    nlinarith [hR, sq_nonneg R, pow_nonneg hR 3, pow_nonneg hR 4]
  have hn1 : 0 ≤ n - 1 := by linarith
  have hn2_non : 0 ≤ n ^ 2 := sq_nonneg n
  have hnpoly : 0 ≤ n ^ 2 * (n - 1) := mul_nonneg hn2_non hn1
  have hn23 : n ^ 2 ≤ n ^ 3 := by nlinarith [hnpoly]
  have hn12 : n ≤ n ^ 2 := by
    have hnpoly' : 0 ≤ n * (n - 1) := mul_nonneg hn0 hn1
    nlinarith [hnpoly']
  have hxn1 : (R + 1) * n ^ 2 ≤ (R + 1) ^ 4 * n ^ 2 :=
    mul_le_mul_of_nonneg_right hxpow hn2_non
  have hxn2 : (R + 1) ^ 4 * n ^ 2 ≤ (R + 1) ^ 4 * n ^ 3 :=
    mul_le_mul_of_nonneg_left hn23 hx4
  have hxn : (R + 1) * n ^ 2 ≤ (R + 1) ^ 4 * n ^ 3 := le_trans hxn1 hxn2
  have hT1_12 : 12 * (R + 1) * n ^ 2 ≤ 12 * (R + 1) ^ 4 * n ^ 3 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hxn (by norm_num : (0 : ℝ) ≤ 12)
  have hx4n3_non : 0 ≤ (R + 1) ^ 4 * n ^ 3 := mul_nonneg hx4 hn3
  have hT1_18 : 12 * (R + 1) ^ 4 * n ^ 3 ≤ 18 * (R + 1) ^ 4 * n ^ 3 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 18) hx4n3_non
  have hT1N : 12 * (R + 1) * n ^ 2 ≤ 18 * (R + 1) ^ 4 * n ^ 3 := le_trans hT1_12 hT1_18
  have h6R : 0 ≤ 6 * R := by nlinarith [hR]
  have hT2a : 6 * R * o ≤ 6 * R * (N * n) := mul_le_mul_of_nonneg_left ho h6R
  have hRR : 6 * R ≤ 6 * (R + 1) := by nlinarith
  have hNn : 0 ≤ N * n := mul_nonneg hN hn0
  have hT2b : 6 * R * (N * n) ≤ 6 * (R + 1) * (N * n) :=
    mul_le_mul_of_nonneg_right hRR hNn
  have hNn12 : N * n ≤ N * n ^ 2 := mul_le_mul_of_nonneg_left hn12 hN
  have h6x : 0 ≤ 6 * (R + 1) := by nlinarith [hR]
  have hT2c : 6 * (R + 1) * (N * n) ≤ 6 * (R + 1) * (N * n ^ 2) :=
    mul_le_mul_of_nonneg_left hNn12 h6x
  have hcoef1 : 6 * (R + 1) ≤ 6 * (R + 1) ^ 4 :=
    mul_le_mul_of_nonneg_left hxpow (by norm_num : (0 : ℝ) ≤ 6)
  have hcoef2 : 6 * (R + 1) ^ 4 ≤ 18 * (R + 1) ^ 4 :=
    mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 18) hx4
  have hcoef : 6 * (R + 1) ≤ 18 * (R + 1) ^ 4 := le_trans hcoef1 hcoef2
  have hNn2 : 0 ≤ N * n ^ 2 := mul_nonneg hN hn2_non
  have hT2d : 6 * (R + 1) * (N * n ^ 2) ≤ 18 * (R + 1) ^ 4 * (N * n ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef hNn2
  have hT2N : 6 * R * o ≤ 18 * (R + 1) ^ 4 * (N * n ^ 2) :=
    le_trans hT2a (le_trans hT2b (le_trans hT2c hT2d))
  have hsum12 : 12 * (R + 1) * n ^ 2 + 6 * R * o + 0 ≤
      18 * (R + 1) ^ 4 * (N * n ^ 2) + 18 * (R + 1) ^ 4 * n ^ 3 := by
    linarith [hT1N, hT2N]
  have hsum_rhs_eq :
      18 * (R + 1) ^ 4 * (N * n ^ 2) + 18 * (R + 1) ^ 4 * n ^ 3 =
        18 * (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by ring
  have hsum : 12 * (R + 1) * n ^ 2 + 6 * R * o + 0 ≤
      18 * (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by
    linarith [hsum12, hsum_rhs_eq]
  exact le_trans hsum hA
