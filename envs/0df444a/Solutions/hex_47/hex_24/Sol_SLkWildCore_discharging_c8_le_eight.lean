-- Prove2me | solution 1 for SLkWildCore.discharging_c8_le_eight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:20:53.240967+00:00
-- url     : https://prove2.me/submissions/108418af-e234-4316-a4b7-2c002c6a04f9

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT
import Theorems.hex_10.hex_60.Thm_SLkWildCore_discharging_c8_forall

open SLkWildCore SLkWildCore.C8Config

theorem solution (c : C8Config) (h : c.orthIndep = true) :
    c.maxIncomingCharge ≤ 8 := by
  cases c with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    exact discharging_c8_forall b0 b1 b2 b3 b4 b5 b6 b7 h
