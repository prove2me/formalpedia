-- Prove2me | solution 2 for QuantumMetrologyGeometry.fujiwara_imai_depolarizing_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:30:01.847012+00:00
-- url     : https://prove2.me/submissions/731853fe-b694-4974-8809-eaa9480d8170

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (N b p q u v : Int) :
    let w := 2 * b - p
    let D1 := 2 * b + (N - 1) * w
    let D2 := D1 * p + (N - 1) * q * q
    let obj :=
      2 * N * b * ((1 + u * u) * p + 2 * u * q + w * v * v) +
      N * (N - 1) * (p + u * q - w * v) * (p + u * q - w * v)
    D1 * D2 * obj - 4 * N * N * b * b * D1 * (p * p - q * q) =
      N * D2 * w * (D1 * v - (N - 1) * (p + u * q)) * (D1 * v - (N - 1) * (p + u * q)) +
      2 * N * b * (D2 * u + 2 * N * b * q) * (D2 * u + 2 * N * b * q) := by
  dsimp only
  grind
