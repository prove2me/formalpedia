-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.vasc_quartic_cyclic_three_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:07:07.032032+00:00
-- url     : https://prove2.me/submissions/8302d788-7285-40a6-9fc0-307ec07801c1

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (a b c : Int) :
    2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 ∧
    3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  have hid : 2 * ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a))
      = (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a) ^ 2
        + (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b) ^ 2
        + (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c) ^ 2 := by grind
  have h1 := sq_nonneg_int (a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a)
  have h2 := sq_nonneg_int (b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b)
  have h3 := sq_nonneg_int (c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c)
  exact ⟨hid, by omega⟩
