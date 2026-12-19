-- Prove2me | solution 1 for McFadden1974.MLE.hasFDerivAt_grad
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:37:37.041298+00:00
-- url     : https://prove2.me/submissions/46485712-9a64-4586-b68a-2b68d85d58bc

import Mathlib
import Definitions.hex_bd.hex_67.Def_McFadden1974_MLE_Model

open McFadden1974.MLE
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000
noncomputable section

private def den {K : ℕ} (d : Data K) (n : Fin d.N) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ i, Real.exp ⟪d.z n i, x⟫

private theorem den_pos {K : ℕ} (d : Data K) (n : Fin d.N) (x : EuclideanSpace ℝ (Fin K)) :
    0 < den d n x := by
  have h : (Finset.univ : Finset (Fin (d.J n))).Nonempty := by
    by_contra! hh
    have a := d.observed n
    rw [hh, Finset.sum_empty] at a
    exact lt_irrefl _ a
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) h

private theorem logD {K : ℕ} (d : Data K) (n : Fin d.N) (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun y => Real.log (den d n y)) (innerSL ℝ (d.zbar n x)) x := by
  have e : HasFDerivAt (den d n)
      (∑ i, Real.exp ⟪d.z n i, x⟫ • innerSL ℝ (d.z n i)) x := by
    unfold den
    apply HasFDerivAt.fun_sum
    intro i _
    exact (innerSL ℝ (d.z n i)).hasFDerivAt.exp
  have h := e.log (den_pos d n x).ne'
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro y
  simp only [innerSL_apply_apply, Data.zbar, sum_inner, real_inner_smul_left,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold Data.P den
  ring

private theorem massOne {K : ℕ} (d : Data K) (n : Fin d.N)
    (x : EuclideanSpace ℝ (Fin K)) : ∑ i, d.P n i x = 1 := by
  simp only [Data.P, ← Finset.sum_div]
  exact div_self (den_pos d n x).ne'

private theorem centered {K : ℕ} (d : Data K) (n : Fin d.N)
    (x y : EuclideanSpace ℝ (Fin K)) :
    ∑ j, d.P n j x * ⟪d.z n j - d.zbar n x, y⟫ = 0 := by
  simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, massOne,
    one_mul, Data.zbar, sum_inner, real_inner_smul_left, sub_self]

private theorem probD {K : ℕ} (d : Data K) (n : Fin d.N) (j : Fin (d.J n))
    (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (d.P n j) (d.P n j x • innerSL ℝ (d.z n j - d.zbar n x)) x := by
  have h : d.P n j = fun u => Real.exp (⟪d.z n j, u⟫ - Real.log (den d n u)) := by
    funext u
    rw [Real.exp_sub, Real.exp_log (den_pos d n u)]
    rfl
  rw [h, map_sub]
  exact ((innerSL ℝ (d.z n j)).hasFDerivAt.fun_sub (logD d n x)).exp

theorem solution {K : ℕ} (d : Data K) (θ : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt d.grad (d.hess θ) θ := by
  have h : HasFDerivAt d.grad
      (∑ n, ∑ j, (-(d.R n : ℝ) •
        (d.P n j θ • innerSL ℝ (d.z n j - d.zbar n θ))).smulRight (d.z n j)) θ := by
    unfold Data.grad
    apply HasFDerivAt.fun_sum
    intro n _
    apply HasFDerivAt.fun_sum
    intro j _
    rw [neg_smul]
    exact (((probD d n j θ).const_mul (d.R n : ℝ)).const_sub (d.S n j : ℝ)).smul_const _
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro y
  simp only [Data.hess, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ← Finset.sum_neg_distrib, Finset.smul_sum, smul_eq_mul, smul_smul, smul_sub,
    neg_mul, neg_smul]
  apply Finset.sum_congr rfl
  intro n _
  simp only [neg_sub, Finset.sum_sub_distrib, mul_assoc, mul_smul (d.R n : ℝ),
    ← Finset.smul_sum, ← Finset.sum_smul, centered, zero_smul, smul_zero,
    zero_sub, Finset.sum_neg_distrib]
