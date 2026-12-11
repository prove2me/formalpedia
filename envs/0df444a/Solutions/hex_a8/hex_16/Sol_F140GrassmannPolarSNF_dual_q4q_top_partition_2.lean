-- Prove2me | solution 2 for F140GrassmannPolarSNF.dual_q4q_top_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:48:01.685642+00:00
-- url     : https://prove2.me/submissions/3f4f799e-5c39-4591-bc51-3b64fdafb3be

import Theorems.hex_1e.hex_d2.Thm_F140GrassmannPolarSNF_dual_q4q_split_identity

open F140GrassmannPolarSNF

theorem solution (q : Int) :
    q * (q - 1) * (q - 1) + 2 * (q * q - 1) = q * (q * q + 1) - 2 := by
  have h := dual_q4q_split_identity q
  have h2 : q * (q * q + 1) = q * (q * q) + q := by rw [Int.mul_add, Int.mul_one]
  omega
