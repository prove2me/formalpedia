-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_qa2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:49:28.751586+00:00
-- url     : https://prove2.me/submissions/4fa41c95-738c-4d4a-a9e8-916e7bef11cc

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C
import Theorems.hex_a1.hex_a2.Thm_NonAbelianADERicciChasms_k3_qa2_sos
import Theorems.hex_db.hex_c6.Thm_NonAbelianADERicciChasms_sq_nonneg

open NonAbelianADERicciChasms

theorem solution (x1 x2 x3 : Int) : 0 ≤ k3_qa2 x1 x2 x3 := by
  rw [k3_qa2_sos]
  have h1 : 0 ≤ (x1 - x3) * (x1 - x3) := sq_nonneg (x1 - x3)
  have h2 : 0 ≤ (x1 - x2) * (x1 - x2) := sq_nonneg (x1 - x2)
  have h3 : 0 ≤ (x3 - x2) * (x3 - x2) := sq_nonneg (x3 - x2)
  have h4 : 0 ≤ x2 * x2 := sq_nonneg x2
  omega
