-- Prove2me | solution 2 for NoncommutativeTraceGeometry.kubo_ando_multiplicative_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:21:58.619311+00:00
-- url     : https://prove2.me/submissions/0ecdde8b-f346-40ac-b618-8bd899b50b0e

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg
import Theorems.hex_90.hex_7a.Thm_NoncommutativeTraceGeometry_sq_pos

open NoncommutativeTraceGeometry

theorem solution
    (s u r : Int) (hs : 0 < s) (hu : 0 < u) (hr : 1 ≤ r)
    (hlo : s ≤ r * u) (hhi : u ≤ r * s) :
    2 * s * u ≤ s ^ 2 + u ^ 2 ∧
    r * (s ^ 2 + u ^ 2) ≤ (r ^ 2 + 1) * (s * u) ∧
    4 * r ^ 2 * (s ^ 2 + u ^ 2) ^ 2 ≤ (r ^ 2 + 1) ^ 2 * (4 * s ^ 2 * u ^ 2) := by
  have h1 : 2 * s * u ≤ s ^ 2 + u ^ 2 := by
    have : s ^ 2 + u ^ 2 - 2 * s * u = (s - u) ^ 2 := by grind
    have := sq_nonneg (s - u)
    omega
  have h2 : r * (s ^ 2 + u ^ 2) ≤ (r ^ 2 + 1) * (s * u) := by
    have hid : (r ^ 2 + 1) * (s * u) - r * (s ^ 2 + u ^ 2) = (r * u - s) * (r * s - u) := by grind
    have hprod : 0 ≤ (r * u - s) * (r * s - u) := Int.mul_nonneg (by omega) (by omega)
    omega
  have h3 : 4 * r ^ 2 * (s ^ 2 + u ^ 2) ^ 2 ≤ (r ^ 2 + 1) ^ 2 * (4 * s ^ 2 * u ^ 2) := by
    have hL_nonneg : 0 ≤ r * (s ^ 2 + u ^ 2) :=
      Int.mul_nonneg (by omega) (by have := sq_pos hs; have := sq_pos hu; omega)
    have hR_nonneg : 0 ≤ (r ^ 2 + 1) * (s * u) := by
      have : 0 < r ^ 2 + 1 := by have := sq_pos (by omega : 0 < r); omega
      exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hdiff : 0 ≤ (r ^ 2 + 1) * (s * u) - r * (s ^ 2 + u ^ 2) := by omega
    have hsum : 0 ≤ (r ^ 2 + 1) * (s * u) + r * (s ^ 2 + u ^ 2) := by omega
    have hsq_diff :
        ((r ^ 2 + 1) * (s * u)) ^ 2 - (r * (s ^ 2 + u ^ 2)) ^ 2
          = ((r ^ 2 + 1) * (s * u) - r * (s ^ 2 + u ^ 2))
            * ((r ^ 2 + 1) * (s * u) + r * (s ^ 2 + u ^ 2)) := by
      grind
    have hprod : 0 ≤ ((r ^ 2 + 1) * (s * u) - r * (s ^ 2 + u ^ 2))
                     * ((r ^ 2 + 1) * (s * u) + r * (s ^ 2 + u ^ 2)) :=
      Int.mul_nonneg hdiff hsum
    have h4 :
        (r ^ 2 + 1) ^ 2 * (4 * s ^ 2 * u ^ 2) - 4 * r ^ 2 * (s ^ 2 + u ^ 2) ^ 2
          = 4 * (((r ^ 2 + 1) * (s * u)) ^ 2 - (r * (s ^ 2 + u ^ 2)) ^ 2) := by
      grind
    omega
  exact ⟨h1, h2, h3⟩
