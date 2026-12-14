-- Prove2me | solution 1 for QChernoffMetric.eq_101
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:40:45.461657+00:00
-- url     : https://prove2.me/submissions/074abab0-d447-4388-8880-ec809930f5e6

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

open QChernoffMetric

namespace QChernoffMetricEq101

/-- First component of the rotated displacement `(dq, dp) O_φ`. -/
theorem rotDisp_zero (φ dq dp : ℝ) :
    rotDisp φ dq dp 0 = dq * Real.cos φ - dp * Real.sin φ := by
  simp only [rotDisp, vecMul, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Ophi, Fin.isValue,
    of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_two, cons_val_one, mul_neg]
  ring

/-- Second component of the rotated displacement `(dq, dp) O_φ`. -/
theorem rotDisp_one (φ dq dp : ℝ) :
    rotDisp φ dq dp 1 = dq * Real.sin φ + dp * Real.cos φ := by
  simp only [rotDisp, vecMul, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Ophi, Fin.isValue,
    of_apply, cons_val', cons_val_one, cons_val_fin_one, Fin.sum_univ_two, cons_val_zero]

/-- The quadratic form of Eq. (100) written out in the coordinates of `v = (dβ, dq, dp, dr, dφ)`. -/
theorem gaussQCForm_eq (β r φ : ℝ) (v : Fin 5 → ℝ) :
    gaussQCForm β r φ v =
      v 0 ^ 2 / (32 * Real.sinh (β / 2) ^ 2) + (v 3 ^ 2 + v 4 ^ 2 * Real.sinh (2 * r) ^ 2) / 2 +
        (Real.exp (-2 * r) * (v 1 * Real.cos φ - v 2 * Real.sin φ) ^ 2 +
          Real.exp (2 * r) * (v 1 * Real.sin φ + v 2 * Real.cos φ) ^ 2) / 2 *
            Real.tanh (β / 4) := by
  simp only [gaussQCForm, rotDisp_zero, rotDisp_one]

/-- Polarization of the quadratic form of Eq. (100): its symmetric bilinear form. -/
theorem polar_gaussQCForm (β r φ : ℝ) (u v : Fin 5 → ℝ) :
    (gaussQCForm β r φ (u + v) - gaussQCForm β r φ u - gaussQCForm β r φ v) / 2 =
      u 0 * v 0 / (32 * Real.sinh (β / 2) ^ 2) +
        (u 3 * v 3 + u 4 * v 4 * Real.sinh (2 * r) ^ 2) / 2 +
        (Real.exp (-2 * r) *
            ((u 1 * Real.cos φ - u 2 * Real.sin φ) * (v 1 * Real.cos φ - v 2 * Real.sin φ)) +
          Real.exp (2 * r) *
            ((u 1 * Real.sin φ + u 2 * Real.cos φ) * (v 1 * Real.sin φ + v 2 * Real.cos φ))) / 2 *
            Real.tanh (β / 4) := by
  simp only [gaussQCForm_eq, Pi.add_apply]
  ring

/-- The metric tensor of Eq. (100), i.e. the Gram matrix of the quadratic form: it is block
diagonal with blocks of sizes `1, 2, 1, 1`. -/
theorem gram5_gaussQCForm (β r φ : ℝ) :
    gram5 (gaussQCForm β r φ) =
      !![1 / (32 * Real.sinh (β / 2) ^ 2), 0, 0, 0, 0;
         0, (Real.exp (-2 * r) * Real.cos φ ^ 2 + Real.exp (2 * r) * Real.sin φ ^ 2) / 2 *
              Real.tanh (β / 4),
            (Real.exp (2 * r) - Real.exp (-2 * r)) * (Real.sin φ * Real.cos φ) / 2 *
              Real.tanh (β / 4), 0, 0;
         0, (Real.exp (2 * r) - Real.exp (-2 * r)) * (Real.sin φ * Real.cos φ) / 2 *
              Real.tanh (β / 4),
            (Real.exp (-2 * r) * Real.sin φ ^ 2 + Real.exp (2 * r) * Real.cos φ ^ 2) / 2 *
              Real.tanh (β / 4), 0, 0;
         0, 0, 0, 1 / 2, 0;
         0, 0, 0, 0, Real.sinh (2 * r) ^ 2 / 2] := by
  ext a b
  -- the entry `(a, b)` is the bilinear form evaluated at the basis vectors `e_a`, `e_b`
  rw [gram5, polar_gaussQCForm]
  -- the 25 entries: insert the coordinates of `e_a`, `e_b` and compare
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne, ne_eq, Fin.reduceEq, zero_ne_one, one_ne_zero, not_false_eq_true,
      of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one] <;>
    ring

/-- Determinant of a real `5 × 5` matrix that is block lower triangular with diagonal blocks of
sizes `1, 2, 1, 1` (all entries above these blocks vanish): two expansions along a first row,
then the formula for `3 × 3` determinants. -/
theorem det_block5 (M : Matrix (Fin 5) (Fin 5) ℝ)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0)
    (h13 : M 1 3 = 0) (h14 : M 1 4 = 0) (h23 : M 2 3 = 0) (h24 : M 2 4 = 0)
    (h34 : M 3 4 = 0) :
    M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) * M 3 3 * M 4 4 := by
  -- expansion along the first row of `M`, whose only nonzero entry is `M 0 0`
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five, h01, h02, h03, h04]
  -- expansion along the first row of the remaining `4 × 4` minor
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  -- the `3 × 3` minors, with all row and column indices evaluated
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, one_mul, Fin.succAbove_zero, submatrix_apply, Fin.succ_zero_eq_one,
    submatrix_submatrix, det_fin_three, Function.comp_apply, Fin.succ_one_eq_two, Fin.reduceSucc,
    Nat.one_mod, pow_one, neg_mul, Fin.succAbove, Fin.castSucc_zero, zero_lt_one, ↓reduceIte,
    Fin.castSucc_one, lt_self_iff_false, Fin.reduceCastSucc, Fin.lt_one_iff, Fin.reduceEq,
    Nat.reduceMod, even_two, Even.neg_pow, one_pow, Fin.reduceLT, Nat.mod_succ, mul_zero, zero_mul,
    add_zero]
  rw [h13, h14, h23, h24, h34]
  ring

/-- Determinant of an explicit block diagonal `5 × 5` matrix with blocks of sizes
`1, 2, 1, 1`. -/
theorem det_blockDiag5 (a b c d e f g : ℝ) :
    Matrix.det !![a, 0, 0, 0, 0; 0, b, c, 0, 0; 0, d, e, 0, 0; 0, 0, 0, f, 0; 0, 0, 0, 0, g] =
      a * (b * e - c * d) * f * g := by
  rw [det_block5 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  rfl

/-- The determinant of the metric tensor of Eq. (100). -/
theorem det_gram5_gaussQCForm (β r φ : ℝ) :
    (gram5 (gaussQCForm β r φ)).det =
      Real.tanh (β / 4) ^ 2 * Real.sinh (2 * r) ^ 2 / (512 * Real.sinh (β / 2) ^ 2) := by
  have hE : Real.exp (-2 * r) * Real.exp (2 * r) = 1 := by
    rw [← Real.exp_add, show -2 * r + 2 * r = 0 by ring, Real.exp_zero]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rw [gram5_gaussQCForm, det_blockDiag5]
  calc _ = Real.tanh (β / 4) ^ 2 * Real.sinh (2 * r) ^ 2 / (512 * Real.sinh (β / 2) ^ 2) *
        (Real.exp (-2 * r) * Real.exp (2 * r)) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 := by ring
    _ = _ := by rw [hE, hcs]; ring

end QChernoffMetricEq101

/-- **Eq. (101)** — the unnormalized quantum Jeffreys prior of single-mode Gaussian states:
`√|det g| = (1/(16√2)) (tanh(β/4)/sinh(β/2)) |sinh 2r|` for the metric tensor `g` of Eq. (100). -/
theorem solution (β : ℝ) (hβ : 0 < β) (r φ : ℝ) :
    Real.sqrt |(gram5 (gaussQCForm β r φ)).det| =
      1 / (16 * Real.sqrt 2) * (Real.tanh (β / 4) / Real.sinh (β / 2)) * |Real.sinh (2 * r)| := by
  -- positivity of the two `β`-dependent factors
  have hsh : 0 < Real.sinh (β / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hth : 0 < Real.tanh (β / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  -- `(16 √2)² = 512`
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (1 / (16 * Real.sqrt 2)) ^ 2 = 1 / 512 := by
    rw [div_pow, mul_pow, h2]
    norm_num
  -- the determinant is a perfect square
  have hdet : (gram5 (gaussQCForm β r φ)).det =
      (1 / (16 * Real.sqrt 2) * (Real.tanh (β / 4) / Real.sinh (β / 2)) *
        Real.sinh (2 * r)) ^ 2 := by
    rw [QChernoffMetricEq101.det_gram5_gaussQCForm, mul_pow, mul_pow, hc, div_pow]
    ring
  have hpos : 0 < 1 / (16 * Real.sqrt 2) * (Real.tanh (β / 4) / Real.sinh (β / 2)) :=
    mul_pos (by positivity) (div_pos hth hsh)
  rw [hdet, abs_sq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hpos]
