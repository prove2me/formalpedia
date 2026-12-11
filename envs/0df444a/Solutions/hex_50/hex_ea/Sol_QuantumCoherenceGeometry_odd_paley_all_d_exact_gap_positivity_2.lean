-- Prove2me | solution 2 for QuantumCoherenceGeometry.odd_paley_all_d_exact_gap_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:27:26.011352+00:00
-- url     : https://prove2.me/submissions/1983f0ac-55b9-4d2d-a118-226bca128f6d

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (d - 1) - d = d * (d - 3) + 1 ∧
    d < (d - 1) * (d - 1) ∧
    d * d < (d - 1) * (d - 1) * d := by
  have h1 : 0 ≤ d * (d - 3) := Int.mul_nonneg (by omega) (by omega)
  have hid : (d - 1) * (d - 1) - d = d * (d - 3) + 1 := by grind
  have hmul : 0 < ((d - 1) * (d - 1) - d) * d := mul_pos_int (by omega) (by omega)
  have hid2 : (d - 1) * (d - 1) * d - d * d = ((d - 1) * (d - 1) - d) * d := by grind
  exact ⟨hid, by omega, by omega⟩
