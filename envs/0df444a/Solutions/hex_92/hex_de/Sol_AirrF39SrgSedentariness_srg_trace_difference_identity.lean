-- Prove2me | solution 1 for AirrF39SrgSedentariness.srg_trace_difference_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:32:43.47243+00:00
-- url     : https://prove2.me/submissions/376f4712-782e-4d19-82bc-faa1ff24c85c

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (n k f g r s : Int)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k) :
    (n - 1) * (r + s) + (f - g) * (r - s) = -(2 * k) := by
  have h1 : (f + g) * (r + s) + (f - g) * (r - s) = 2 * (f * r + g * s) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    omega
  rw [hsum, htr] at h1
  omega
