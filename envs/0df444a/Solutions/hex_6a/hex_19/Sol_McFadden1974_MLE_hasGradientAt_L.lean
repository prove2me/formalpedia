-- Prove2me | solution 1 for McFadden1974.MLE.hasGradientAt_L
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:36:53.206904+00:00
-- url     : https://prove2.me/submissions/94b12691-0241-4141-abc8-0f20c5f198c7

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

private theorem loglike {K : ℕ} (d : Data K) :
    d.L = fun x => d.C - ∑ n, ∑ i, (d.S n i : ℝ) *
      (Real.log (den d n x) - ⟪d.z n i, x⟫) := by
  funext x
  unfold Data.L
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i _
  simp only [inner_sub_left, Real.exp_sub, ← Finset.sum_div]
  change _ * Real.log (den d n x / Real.exp ⟪d.z n i, x⟫) = _
  rw [Real.log_div (den_pos d n x).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem solution {K : ℕ} (d : Data K) (θ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt d.L (d.grad θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, loglike]
  have h : HasFDerivAt (fun x => ∑ n, ∑ i, (d.S n i : ℝ) *
        (Real.log (den d n x) - ⟪d.z n i, x⟫))
      (∑ n, ∑ i, (d.S n i : ℝ) • (innerSL ℝ (d.zbar n θ) - innerSL ℝ (d.z n i))) θ := by
    apply HasFDerivAt.fun_sum
    intro n _
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((logD d n θ).sub (innerSL ℝ (d.z n i)).hasFDerivAt).const_mul _
  convert h.const_sub d.C using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro y
  simp only [InnerProductSpace.toDual_apply_apply, Data.grad, sum_inner,
    real_inner_smul_left, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, innerSL_apply_apply,
    smul_eq_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, neg_sub, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul, Data.zbar, sum_inner, real_inner_smul_left]
  simp [Data.R]
