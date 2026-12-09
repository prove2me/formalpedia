-- Prove2me | solution 1 for IntRootFindingCore.iabs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:54:11.527892+00:00
-- url     : https://prove2.me/submissions/f59265da-7f39-4d38-9a3c-b36e4981261a

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (z : Int) : 0 ≤ iabs z := by
  unfold iabs; split <;> omega
