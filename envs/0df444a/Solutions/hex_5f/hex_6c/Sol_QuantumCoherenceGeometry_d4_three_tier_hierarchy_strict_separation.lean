-- Prove2me | solution 1 for QuantumCoherenceGeometry.d4_three_tier_hierarchy_strict_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:24:47.925938+00:00
-- url     : https://prove2.me/submissions/af852fbe-4496-4dcc-92f9-a9327ff159db

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (Z u w : Int)
    (hZ : 0 < Z) (hu_gt : Z < u) (hu_sq : u * u ≤ 2 * (Z * Z))
    (hw_phi : (2 * w - Z) * (2 * w - Z) ≤ 5 * (Z * Z)) :
    (2 * u - Z) * (2 * u - Z) < 5 * (Z * Z) ∧
    w * w < 3 * (Z * Z) := by
  have h1 : 0 < Z * (u - Z) := mul_pos_int hZ (by omega)
  have hid1 : 5 * (Z * Z) - (2 * u - Z) * (2 * u - Z)
      = 4 * (2 * (Z * Z) - u * u) + 4 * (Z * (u - Z)) := by grind
  have hw_lt : w < 2 * Z := by
    by_cases h : w < 2 * Z
    · exact h
    · have hge : 3 * Z ≤ 2 * w - Z := by omega
      have hsq : (3 * Z) * (3 * Z) ≤ (2 * w - Z) * (2 * w - Z) := by
        have hdiff : (2 * w - Z) * (2 * w - Z) - (3 * Z) * (3 * Z)
            = ((2 * w - Z) - 3 * Z) * ((2 * w - Z) + 3 * Z) := by grind
        have hnn : 0 ≤ ((2 * w - Z) - 3 * Z) * ((2 * w - Z) + 3 * Z) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
      have h9 : 5 * (Z * Z) < (3 * Z) * (3 * Z) := by
        have hzz : 0 < Z * Z := mul_pos_int hZ hZ
        have hrew : (3 * Z) * (3 * Z) - 5 * (Z * Z) = 4 * (Z * Z) := by grind
        omega
      omega
  have hzw : 0 < Z * (2 * Z - w) := mul_pos_int hZ (by omega)
  have hid2 : 4 * (3 * (Z * Z) - w * w)
      = (5 * (Z * Z) - (2 * w - Z) * (2 * w - Z)) + 4 * (Z * (2 * Z - w)) := by grind
  exact ⟨by omega, by omega⟩
