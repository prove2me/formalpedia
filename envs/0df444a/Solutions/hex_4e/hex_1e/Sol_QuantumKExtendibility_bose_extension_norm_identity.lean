-- Prove2me | solution 1 for QuantumKExtendibility.bose_extension_norm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:30:02.643088+00:00
-- url     : https://prove2.me/submissions/5c92baac-7e06-4a71-96f8-affe6a8046e8

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k P0 D : Int) :
    k * P0 + (D - P0) = (k - 1) * P0 + D := by
  rw [Int.sub_mul, Int.one_mul]
  omega
