-- Prove2me | solution 1 for BuenoPerez2026.deletion_ineq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:10.985318+00:00
-- url     : https://prove2.me/submissions/136c6700-d4c2-4df2-a501-cd5f3fa19300

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (k d p q r : ℝ) (hk : 0 < k) (hd : 0 < d) :
    k / (k + d) * (p - q) ^ 2 ≤ k / d * (p - r) ^ 2 + (r - q) ^ 2 := by
  have h1 : k / d * (p - r) ^ 2 + (r - q) ^ 2 - k / (k + d) * (p - q) ^ 2
      = (k*(p-r) - d*(r-q))^2 / (d*(k+d)) := by
    field_simp; ring
  have h2 : 0 ≤ (k*(p-r) - d*(r-q))^2 / (d*(k+d)) := by positivity
  linarith


