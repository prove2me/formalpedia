-- Prove2me | solution 2 for QuantumMetrologyGeometry.depolarizing_primal_cauchy_schwarz_opt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:31:46.002603+00:00
-- url     : https://prove2.me/submissions/8c327619-e9ce-42b9-9460-4274b1853574

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg

open QuantumMetrologyGeometry

theorem solution (x y u v : Int) :
    (x * x * u + y * y * v) * (u + v) - (x + y) * (x + y) * u * v =
    (x * u - y * v) * (x * u - y * v) ∧
    (x + y) * (x + y) * u * v ≤ (x * x * u + y * y * v) * (u + v) := by
  have hsq : 0 ≤ (x * u - y * v) * (x * u - y * v) := int_mul_self_nonneg (x * u - y * v)
  exact ⟨by grind, by grind⟩
