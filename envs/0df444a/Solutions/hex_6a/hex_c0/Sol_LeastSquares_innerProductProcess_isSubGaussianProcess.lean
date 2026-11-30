-- Prove2me | solution 1 for LeastSquares.innerProductProcess_isSubGaussianProcess
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:03.760398+00:00
-- url     : https://prove2.me/submissions/c3ac0c4b-d556-4192-b686-ada8d24f02d3

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_55.hex_f1.Thm_LeastSquares_innerProductProcess_sub
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) :
    let μ := stdGaussianPi n
    let Z := fun (v : EmpiricalSpace n) (w : Fin n → ℝ) => innerProductProcess n v w
    let σ := subGaussianParam n  -- = 1/√n
    IsSubGaussianProcess μ Z σ := by
  intro μ Z σ v₁ v₂ t
  have h_diff : ∀ w, Z v₁ w - Z v₂ w = innerProductProcess n (v₁ - v₂) w :=
    innerProductProcess_sub n v₁ v₂
  simp_rw [h_diff]
  have h_dist : dist v₁ v₂ = empiricalNorm n (v₁ - v₂) := rfl
  rw [h_dist]
  set d := v₁ - v₂
  set a : Fin n → ℝ := fun i => (n : ℝ)⁻¹ * d i with ha_def
  haveI : NeZero n := ⟨ne_of_gt hn⟩
  have h_inner_eq_sum : ∀ w : Fin n → ℝ, innerProductProcess n d w = ∑ i, a i * w i := fun w => by
    unfold innerProductProcess
    rw [Finset.mul_sum]
    congr 1
    ext i
    rw [ha_def]
    ring
  conv_lhs => arg 2; ext w; rw [h_inner_eq_sum]
  have h_exp_form : ∀ w : Fin n → ℝ, t * ∑ i, a i * w i = ∑ i, t * a i * w i := fun w => by
    rw [Finset.mul_sum]
    congr 1; ext i; ring
  have h_exp_prod : ∀ w : Fin n → ℝ,
      Real.exp (∑ i, t * a i * w i) = ∏ i : Fin n, Real.exp (t * a i * w i) := fun w => by
    exact Real.exp_sum (Finset.univ) (fun i => t * a i * w i)
  conv_lhs => arg 2; ext w; rw [h_exp_form, h_exp_prod]
  have h_fubini : (∫ w : (i : Fin n) → ℝ, ∏ i, Real.exp (t * a i * w i) ∂(stdGaussianPi n)) =
      ∏ i : Fin n, ∫ x : ℝ, Real.exp (t * a i * x) ∂(gaussianReal 0 1) := by
    have h := @integral_fin_nat_prod_eq_prod ℝ _ n (fun _ => ℝ) _ (fun _ => gaussianReal 0 1) _
        (fun i x => Real.exp (t * a i * x))
    convert h using 1
    rw [GaussianMeasure.stdGaussianPi]
  rw [h_fubini]
  have h_mgf : ∀ i : Fin n, ∫ x : ℝ, Real.exp (t * a i * x) ∂(gaussianReal 0 1) =
      Real.exp ((t * a i)^2 / 2) := fun i => by
    have h_map : Measure.map id (gaussianReal 0 1) = gaussianReal 0 1 := Measure.map_id
    have hmgf := mgf_gaussianReal h_map (t * a i)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, zero_add, one_mul] at hmgf
    convert hmgf using 2
  simp_rw [h_mgf]
  rw [← Real.exp_sum]
  apply le_of_eq; congr 1
  have h_sum_sq : ∑ i : Fin n, (t * a i)^2 / 2 = t^2 / 2 * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [h_sum_sq]
  have h_a_sq : ∑ i : Fin n, (a i)^2 = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i, (d i)^2 := by
    simp_rw [ha_def, mul_pow, ← Finset.mul_sum]; ring
  rw [h_a_sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_norm_sq : (empiricalNorm n d)^2 = (n : ℝ)⁻¹ * ∑ i, (d i)^2 := empiricalNorm_sq n d
  rw [h_norm_sq]
  have hσ_sq : σ^2 = 1 / n := by
    show (subGaussianParam n)^2 = 1 / n
    simp only [subGaussianParam, div_pow, one_pow, sq_sqrt (le_of_lt hn_pos)]
  rw [hσ_sq]; ring
end LeastSquares
