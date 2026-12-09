-- Prove2me | solution 1 for BesselWronskianParity.bump_sigma_uniform_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:04:20.238992+00:00
-- url     : https://prove2.me/submissions/bebcd51b-d880-4da7-a45f-1fcf3a49b99f

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
import Theorems.hex_b8.hex_4d.Thm_BesselWronskianParity_int_sq_nonneg

open BesselWronskianParity

theorem solution
    (beta R sn sd : Int) (hsn : 0 < sn) (hle : sn ≤ sd) :
    - ((beta - R) * (beta - R) * (sd * sd)) ≤ - ((beta - R) * (beta - R) * (sn * sn)) := by
  have hsq : 0 ≤ (beta - R) * (beta - R) := int_sq_nonneg (beta - R)
  have hsd : 0 < sd := by omega
  have hle_sq : sn * sn ≤ sd * sd := by
    have h1 : sn * sn ≤ sn * sd := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hsn)
    have h2 : sn * sd ≤ sd * sd := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hsd)
    omega
  have hmul : (beta - R) * (beta - R) * (sn * sn) ≤ (beta - R) * (beta - R) * (sd * sd) :=
    Int.mul_le_mul_of_nonneg_left hle_sq hsq
  omega
