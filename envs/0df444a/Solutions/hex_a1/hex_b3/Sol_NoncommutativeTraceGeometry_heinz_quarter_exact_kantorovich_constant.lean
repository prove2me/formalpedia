-- Prove2me | solution 1 for NoncommutativeTraceGeometry.heinz_quarter_exact_kantorovich_constant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:17:36.967599+00:00
-- url     : https://prove2.me/submissions/cf767b0c-9cf5-43ac-89c2-f4a9dfc0a57b

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg
import Theorems.hex_90.hex_7a.Thm_NoncommutativeTraceGeometry_sq_pos

open NoncommutativeTraceGeometry

theorem solution
    (r s : Int) (hr : 0 < r) (hs : 0 < s) :
    let k := r ^ 2
    let s2 := s ^ 2
    (r - s) ^ 2 * r * s * (r + s) ^ 2 = r * s * (k - s2) ^ 2 ∧
    0 < 4 * r * s ∧
    4 * r * s ≤ (r + s) ^ 2 ∧
    (r ≠ s → 4 * r * s < (r + s) ^ 2) := by
  intro k s2
  have h1 : (r - s) ^ 2 * r * s * (r + s) ^ 2 = r * s * (k - s2) ^ 2 := by grind
  have hpos_rs : 0 < 4 * r * s := by
    have : 0 < r * s := Int.mul_pos hr hs
    have : 4 * r * s = 4 * (r * s) := by grind
    omega
  have hgap : (r + s) ^ 2 - 4 * r * s = (r - s) ^ 2 := by grind
  have hsq : 0 ≤ (r - s) ^ 2 := sq_nonneg (r - s)
  refine ⟨h1, hpos_rs, by omega, fun hne => ?_⟩
  have hpos : 0 < (r - s) ^ 2 := by
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have : (r - s) ^ 2 = (s - r) ^ 2 := by grind
      rw [this]; exact sq_pos (by omega)
    · exact sq_pos (by omega)
  omega
