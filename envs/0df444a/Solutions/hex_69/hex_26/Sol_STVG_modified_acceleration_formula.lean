-- Prove2me | solution 1 for STVG.modified_acceleration_formula
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T21:09:28.025726+00:00
-- url     : https://prove2.me/submissions/b989ce71-9dd7-470a-9b51-f79e326508ba

import Definitions.hex_d7.hex_f0.Def_STVG_weak_field
namespace STVG

theorem modified_acceleration_formula
    (G₀ M M₀ r₀ r : ℝ)
    (hG₀ : 0 < G₀) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    accelerationEq51 (effectiveGInfinity G₀ M₀ M) M
        (yukawaAmplitude G₀ M M₀) r₀ r =
      modifiedAcceleration G₀ M M₀ r₀ r := by
  unfold accelerationEq51 effectiveGInfinity yukawaAmplitude modifiedAcceleration
  have hs : Real.sqrt (M * M₀) = M * Real.sqrt (M₀ / M) := by
    rw [show M * M₀ = M ^ 2 * (M₀ / M) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hM.le]
  rw [hs]
  ring

end STVG

theorem solution
    (G₀ M M₀ r₀ r : ℝ)
    (hG₀ : 0 < G₀) (hM : 0 < M) (hM₀ : 0 ≤ M₀)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    STVG.accelerationEq51 (STVG.effectiveGInfinity G₀ M₀ M) M
        (STVG.yukawaAmplitude G₀ M M₀) r₀ r =
      STVG.modifiedAcceleration G₀ M M₀ r₀ r :=
  STVG.modified_acceleration_formula G₀ M M₀ r₀ r hG₀ hM hM₀ hr₀ hr
