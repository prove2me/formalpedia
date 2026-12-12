-- Prove2me | solution 1 for NoncommutativeTraceGeometry.kubo_ando_multiplicative_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:18:41.471199+00:00
-- url     : https://prove2.me/submissions/89b862c1-5718-49ca-be50-437084d4dacd

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (s u r : Int) (hs : 0 < s) (hu : 0 < u) (hr : 1 ≤ r)
    (hlo : s ≤ r * u) (hhi : u ≤ r * s) :
    2 * s * u ≤ s ^ 2 + u ^ 2 ∧
    r * (s ^ 2 + u ^ 2) ≤ (r ^ 2 + 1) * (s * u) ∧
    4 * r ^ 2 * (s ^ 2 + u ^ 2) ^ 2 ≤ (r ^ 2 + 1) ^ 2 * (4 * s ^ 2 * u ^ 2) := by
  have h1 : r * (s ^ 2 + u ^ 2) ≤ (r ^ 2 + 1) * (s * u) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)]
  refine ⟨by nlinarith [sq_nonneg (s - u)], h1, ?_⟩
  have h0 : 0 ≤ r * (s ^ 2 + u ^ 2) := by positivity
  have := mul_self_le_mul_self h0 h1
  nlinarith [this]
