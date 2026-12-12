-- Prove2me | solution 1 for ConvexBodyAffineGeometry.hadamard_3x3_schur_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:50:44.419424+00:00
-- url     : https://prove2.me/submissions/cb2af0eb-dcc5-4121-8162-3aca70bf7af5

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution
    (a b c d e f : Int) (ha : 0 < a) (hc : 0 < c) (hM12 : 0 ≤ a * b - d ^ 2) :
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 ∧
    detB ≤ a * b * c := by
  intro detB
  have hid : a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 := by
    grind
  have h1 : 0 ≤ a * c * d ^ 2 := by
    have hac : 0 ≤ a * c := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg hac (sq_nonneg d)
  have h2 : 0 ≤ (a * f - d * e) ^ 2 := sq_nonneg (a * f - d * e)
  have h3 : 0 ≤ (a * b - d ^ 2) * e ^ 2 := Int.mul_nonneg hM12 (sq_nonneg e)
  have hprod : 0 ≤ a * (a * b * c - detB) := by omega
  have hle : detB ≤ a * b * c := by
    by_cases hok : detB ≤ a * b * c
    · exact hok
    · have hpos : 0 < a * (detB - a * b * c) := Int.mul_pos ha (by omega)
      have : a * (a * b * c - detB) = -(a * (detB - a * b * c)) := by grind
      omega
  exact ⟨hid, hle⟩
