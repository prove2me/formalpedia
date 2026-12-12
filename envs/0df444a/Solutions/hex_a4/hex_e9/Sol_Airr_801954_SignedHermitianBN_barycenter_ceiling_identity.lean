-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.barycenter_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:09:52.24543+00:00
-- url     : https://prove2.me/submissions/fe7f3dcb-f5e5-4908-b389-19c1cffe7197

import Theorems.hex_54.hex_5b.Thm_Airr_801954_SignedHermitianBN_int_add_sq
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (M u : Int) :
    1 + M + 2 * u = (1 + u) ^ 2 + (M - u ^ 2) := by
  rw [int_pow2_eq, int_pow2_eq, int_add_sq]
  omega
