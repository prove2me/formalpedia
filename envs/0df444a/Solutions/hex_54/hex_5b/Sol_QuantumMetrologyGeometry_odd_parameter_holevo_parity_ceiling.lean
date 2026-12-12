-- Prove2me | solution 1 for QuantumMetrologyGeometry.odd_parameter_holevo_parity_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:03.52924+00:00
-- url     : https://prove2.me/submissions/c3bc2814-cd1d-4585-8c6c-fb8fedda3718

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (k kn kd : Int) (hk : 1 ≤ k) (hkn0 : 0 ≤ kn) (hkn : kn ≤ kd) (hkd : 0 < kd) :
    let p := 2 * k + 1
    p * kd ≤ p * kd + 2 * k * kn ∧
    p * kd + 2 * k * kn ≤ (2 * p - 1) * kd ∧
    p * kd + 2 * k * kn < 2 * p * kd := by
  intro p; simp only [p]
  have := Int.mul_le_mul_of_nonneg_left hkn (show (0:Int) ≤ 2*k by omega)
  have := Int.mul_nonneg (show (0:Int) ≤ 2*k by omega) hkn0
  refine ⟨by linarith, by nlinarith, by nlinarith⟩
