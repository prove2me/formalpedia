-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.ud_edge_slack_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:13:20.993945+00:00
-- url     : https://prove2.me/submissions/f2def5f5-2269-478b-b26f-6582fc87a6cb

import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (s : Int) :
    2 * (1 - s) = (1 - s) ^ 2 + (1 - s ^ 2) := by
  rw [int_pow2_eq, int_pow2_eq, int_sub_sq]
  omega
