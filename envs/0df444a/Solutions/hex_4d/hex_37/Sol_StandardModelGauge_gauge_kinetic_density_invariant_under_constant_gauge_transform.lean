-- Prove2me | solution 1 for StandardModelGauge.gauge_kinetic_density_invariant_under_constant_gauge_transform
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:15.228001+00:00
-- url     : https://prove2.me/submissions/4df0eef8-1460-46d5-9e85-e844aae1ccc2

import Definitions.hex_88.hex_fb.Def_standardModelGaugeCurvature
import Theorems.hex_de.hex_bb.Thm_StandardModelGauge_curvature_covariant_under_constant_gauge_transform

set_option autoImplicit false

theorem solution (n : ℕ)
    (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (dA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (coupling : ℂ) (weight : Fin 4 → Fin 4 → ℂ)
    (U V : Matrix (Fin n) (Fin n) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    standardModelGaugeKineticDensity n
        (standardModelConstantGaugeTransform n U V A)
        (standardModelConstantGaugeTransformDerivative n U V dA)
        coupling weight =
      standardModelGaugeKineticDensity n A dA coupling weight := by
  unfold standardModelGaugeKineticDensity
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  apply congrArg (fun t : ℂ => weight μ ν * t)
  rw [StandardModelGauge.curvature_covariant_under_constant_gauge_transform
    n A dA coupling U V hVU μ ν]
  let F := standardModelGaugeCurvature n A dA coupling μ ν
  change Matrix.trace ((U * F * V) * (U * F * V)) = Matrix.trace (F * F)
  have hmul : (U * F * V) * (U * F * V) = U * (F * F) * V := by
    calc
      (U * F * V) * (U * F * V) = U * F * (V * U) * F * V := by
        simp only [mul_assoc]
      _ = U * (F * F) * V := by
        rw [hVU]
        simp only [mul_one, mul_assoc]
  rw [hmul]
  calc
    Matrix.trace (U * (F * F) * V) = Matrix.trace (V * (U * (F * F))) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (F * F) := by
      rw [← mul_assoc, hVU, one_mul]
