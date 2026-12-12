-- Prove2me | solution 2 for QuantumMetrologyGeometry.odd_parameter_holevo_parity_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:27:47.867657+00:00
-- url     : https://prove2.me/submissions/dd0174fe-aad3-44d4-8f54-b01538f940be

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (k kn kd : Int) (hk : 1 ≤ k) (hkn0 : 0 ≤ kn) (hkn : kn ≤ kd) (hkd : 0 < kd) :
    let p := 2 * k + 1
    p * kd ≤ p * kd + 2 * k * kn ∧
    p * kd + 2 * k * kn ≤ (2 * p - 1) * kd ∧
    p * kd + 2 * k * kn < 2 * p * kd := by
  dsimp only
  have hlo : 0 ≤ 2 * k * kn := Int.mul_nonneg (by omega) hkn0
  have hmul : 2 * k * kn ≤ 2 * k * kd := Int.mul_le_mul_of_nonneg_left hkn (by omega)
  refine ⟨by omega, by grind, by grind⟩
