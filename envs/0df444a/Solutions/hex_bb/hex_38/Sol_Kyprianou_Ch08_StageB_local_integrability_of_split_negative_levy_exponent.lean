-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.local_integrability_of_split_negative_levy_exponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:41:55.705947+00:00
-- url     : https://prove2.me/submissions/28e3069e-b7e0-4763-b517-1640a5302195

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Theorems.hex_1f.hex_27.Thm_Kyprianou_Ch08_StageB_large_negative_jump_log_moment_local_integrability
import Theorems.hex_57.hex_8e.Thm_Kyprianou_Ch08_StageB_small_negative_jump_second_moment_local_integrability

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (d s : ℝ)
    (Jsmall Jlarge : Measure ℝ) [SigmaFinite Jsmall] [IsFiniteMeasure Jlarge]
    (hSmall : ∀ᵐ b ∂Jsmall, 0 ≤ b) (hSq : Integrable (fun b : ℝ => b^2) Jsmall)
    (hLarge : ∀ᵐ b ∂Jlarge, 1 ≤ b) (hLog : Integrable Real.log Jlarge)
    (hψ : ∀ v : ℝ, 0 < v → ψ v =
      d*v + s*v^2 + (∫ b, Real.exp (-b*v)-1+b*v ∂Jsmall) -
        ∫ b, 1-Real.exp (-b*v) ∂Jlarge) :
    ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v/v) volume 0 u := by
  intro u hu
  have hS := Kyprianou.Ch08.StageB.small_negative_jump_second_moment_local_integrability
    Jsmall hSmall hSq u hu
  have hL := Kyprianou.Ch08.StageB.large_negative_jump_log_moment_local_integrability
    Jlarge hLarge hLog u hu
  let K := fun v : ℝ => d + s*v +
    (∫ b, (Real.exp (-b*v)-1+b*v)/v ∂Jsmall) - ∫ b, (1-Real.exp (-b*v))/v ∂Jlarge
  have hC : Continuous (fun v : ℝ => d+s*v) := by fun_prop
  have hK : IntervalIntegrable K volume 0 u := ((hC.intervalIntegrable 0 u).add hS).sub hL
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le] at hK ⊢
  apply hK.congr_fun _ measurableSet_Ioc
  intro v hv
  have hv0 : 0 < v := hv.1
  change K v = ψ v/v
  dsimp only [K]
  rw [integral_div, integral_div, hψ v hv0]
  field_simp [hv0.ne'] <;> ring
