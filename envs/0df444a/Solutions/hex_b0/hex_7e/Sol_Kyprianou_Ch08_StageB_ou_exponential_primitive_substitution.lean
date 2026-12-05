-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.ou_exponential_primitive_substitution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:16.460605+00:00
-- url     : https://prove2.me/submissions/07a3481e-ac6e-4887-ab67-09465c36b07f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (r v t : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hψ : ContinuousOn ψ (Ioi 0))
    (hLoc : ∀ b : ℝ, 0 < b → IntervalIntegrable (fun u => ψ u/u) volume 0 b) :
    let c := Real.exp (-r*t)
    let A := fun z : ℝ => (1/r) * (∫ u in (0:ℝ)..z, ψ u/u)
    (∫ u in (0:ℝ)..t, ψ (v * Real.exp (-r*(t-u)))) = A v - A (c*v) := by
  let U := fun u : ℝ => v*Real.exp (-r*(t-u))
  let Q := fun z : ℝ => ψ z/z
  have hU (u : ℝ) : 0 < U u := mul_pos hv (Real.exp_pos _)
  have hC : Continuous U := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hD (u : ℝ) : HasDerivAt U (r*U u) u := by
    have hLin : HasDerivAt (fun x : ℝ => -r*(t-x)) r u := by
      simpa only [zero_sub,neg_mul_neg,mul_one,Pi.sub_apply,id_eq] using
        (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-r))
    have h := hLin.exp.const_mul v
    change HasDerivAt U (v*(Real.exp (-r*(t-u))*r)) u at h
    convert h using 1 <;> dsimp only [U] <;> ring
  have hQ : ContinuousOn Q (Ioi 0) :=
    hψ.div continuousOn_id (fun _ h => ne_of_gt h)
  have hI := intervalIntegral.integral_comp_mul_deriv'
    (a := (0:ℝ)) (b := t) (g := Q) (fun u _ => hD u)
    (continuous_const.mul hC).continuousOn
    (hQ.mono (by rintro _ ⟨u,_,rfl⟩; exact hU u))
  have hE (u : ℝ) : (Q ∘ U) u * (r*U u) = r*ψ (U u) := by
    simp only [Function.comp_apply,Q]
    field_simp [(hU u).ne']
    <;> ring
  simp_rw [hE] at hI
  rw [intervalIntegral.integral_const_mul] at hI
  have hUv : U t = v := by simp [U]
  rw [hUv] at hI
  have hDiff := intervalIntegral.integral_interval_sub_left (hLoc v hv) (hLoc (U 0) (hU 0))
  dsimp only
  change (∫ u in (0:ℝ)..t, ψ (U u)) =
    (1/r)*(∫ u in (0:ℝ)..v, Q u)-(1/r)*(∫ u in (0:ℝ)..(Real.exp (-r*t)*v), Q u)
  have hU0 : Real.exp (-r*t)*v = U 0 := by simp [U,mul_comm]
  rw [hU0, ← mul_sub, hDiff, ← hI]
  field_simp
