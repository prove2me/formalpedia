-- Prove2me | solution 1 for Noba2021.Bridges.gaussianDriftAffineKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:18:15.606033+00:00
-- url     : https://prove2.me/submissions/dc8f9915-9836-423a-812d-b3bd74c03e55

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (v : ℝ≥0) (b : ℝ) (t : ℝ≥0) :
    let N := gaussianReal 0 v
    Integrable (fun z : ℝ => z) N ∧ Integrable (fun z : ℝ => z^2) N ∧
    Integrable (fun z : ℝ => |z|^3) N ∧
    (∫ z, z ∂N)=0 ∧ (∫ z, z^2 ∂N)=(v:ℝ) ∧
    N.map (fun z => b*(t:ℝ)+Real.sqrt (t:ℝ)*z) =
      gaussianReal (b*(t:ℝ)) (t*v) := by
  dsimp only
  let N := gaussianReal 0 v
  have h₁ : Integrable (fun z : ℝ => z) N :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ:=0) (v:=v) 1)
  have h₂ : Integrable (fun z : ℝ => z^2) N :=
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2).integrable_sq
  have h₃ : Integrable (fun z : ℝ => |z|^3) N := by
    have H := (memLp_id_gaussianReal (μ:=0) (v:=v) 3).integrable_norm_rpow'
    change Integrable (fun z : ℝ => |z| ^ (3 : ℝ)) N at H
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using H
  have hM : (∫ z, z ∂N)=0 := integral_id_gaussianReal
  have hV : (∫ z, z^2 ∂N)=(v:ℝ) := by
    have H := variance_id_gaussianReal (μ:=0) (v:=v)
    change Var[id; N]=(v:ℝ) at H
    rw [variance_eq_integral measurable_id.aemeasurable] at H
    change (∫ z, (z-(∫ x, x ∂N))^2 ∂N)=(v:ℝ) at H
    simpa only [hM,sub_zero] using H
  refine ⟨h₁,h₂,h₃,hM,hV,?_⟩
  let s := Real.sqrt (t:ℝ)
  let a := b*(t:ℝ)
  have hS : NNReal.mk (s^2) (sq_nonneg s)=t := NNReal.coe_injective (Real.sq_sqrt t.coe_nonneg)
  change N.map (fun z => a+s*z)=gaussianReal a (t*v)
  rw [show (fun z : ℝ => a+s*z)=(a+·) ∘ (s*·) from rfl,← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show N=gaussianReal 0 v from rfl,gaussianReal_map_const_mul,gaussianReal_map_const_add,hS]
  simp
