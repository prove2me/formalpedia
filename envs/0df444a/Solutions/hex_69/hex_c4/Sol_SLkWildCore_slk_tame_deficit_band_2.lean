-- Prove2me | solution 2 for SLkWildCore.slk_tame_deficit_band
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:24:27.375569+00:00
-- url     : https://prove2.me/submissions/365eebfe-a7ab-4e1f-870b-6378d6f13fc7

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (k : Nat) (hk : k ≥ 3) :
    2 * k + 1 ≤ 3 * (2 * k - 2) ∧ 2 * (2 * k - 2) > 2 * k + 1 := by
  omega
