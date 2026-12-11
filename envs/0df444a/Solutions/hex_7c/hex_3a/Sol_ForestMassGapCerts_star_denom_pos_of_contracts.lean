-- Prove2me | solution 1 for ForestMassGapCerts.star_denom_pos_of_contracts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:48:15.694758+00:00
-- url     : https://prove2.me/submissions/7f1b2e00-f999-4d51-b821-c241b732f2cd

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution (d p q : Nat) (hd : d >= 2) (h : starContracts d p q) :
    2 * (d - 2) * p * q + 2 * (d - 1) * p * p < q * q := by
  unfold starContracts at h
  have h1 : 2 * (d - 2) <= 4 * d - 6 := by omega
  have h2 : 2 * (d - 1) <= 4 * (d - 1) := by omega
  have h3 : 2 * (d - 2) * p * q <= (4 * d - 6) * p * q := by
    exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right p h1)
  have h4 : 2 * (d - 1) * p * p <= 4 * (d - 1) * p * p := by
    exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right p h2)
  omega
