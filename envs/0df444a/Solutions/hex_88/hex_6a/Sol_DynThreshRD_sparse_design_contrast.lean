-- Prove2me | solution 1 for DynThreshRD.sparse_design_contrast
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:04:02.371228+00:00
-- url     : https://prove2.me/submissions/c24e036e-f494-4861-aced-78cdbce2aed3

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Finset Matrix Set
noncomputable section

private lemma last3 {α : Type*} (a : α) (v : Fin 2 → α) : Matrix.vecCons a v (2:Fin 3) = v 1 := rfl

private lemma triangular_moment (n : ℕ) : kappa triangle n = 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  unfold kappa
  have he : EqOn (fun x : ℝ => x^n*triangle x) (fun x => x^n-x^(n+1)) (uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hx
    simp [triangle,abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2),pow_succ]; ring
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_pow,integral_pow]
  push_cast
  simp
  ring
private lemma matrixEq : Mlim triangle =
    !![(1/4:ℝ),1/6,1/12;1/6,1/6,1/12;1/12,1/12,1/18] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Mlim,triangular_moment,Matrix.vecMulVec_apply]

theorem solution (u : ℝ) :
    ((Mlim triangle)⁻¹ *ᵥ (![1/2,0,1/6] - ![1,u,u])) 0 = 12*(u-1/2) := by
  have hi : (Mlim triangle)⁻¹ = !![(12:ℝ),-12,0;-12,36,-36;0,-36,72] := by
    apply Matrix.inv_eq_left_inv
    rw [matrixEq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,last3,Matrix.one_apply]
  rw [hi]
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,last3]
  ring
