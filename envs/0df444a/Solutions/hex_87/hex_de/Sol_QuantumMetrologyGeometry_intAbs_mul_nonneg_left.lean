-- Prove2me | solution 1 for QuantumMetrologyGeometry.intAbs_mul_nonneg_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:25:45.897537+00:00
-- url     : https://prove2.me/submissions/5b138bdc-7ee4-4c23-aeb4-62b9fa97e2b7

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution {w x : Int} (hw : 0 ≤ w) :
    intAbs (w * x) = w * intAbs x := by
  unfold intAbs
  split
  · rename_i hwx
    split
    · rfl
    · rename_i hnx
      have h1 : 0 ≤ w * (-x) := Int.mul_nonneg hw (by omega)
      have h2 : w * (-x) = -(w * x) := by grind
      omega
  · rename_i hnwx
    split
    · rename_i hx
      have h1 : 0 ≤ w * x := Int.mul_nonneg hw hx
      omega
    · grind
