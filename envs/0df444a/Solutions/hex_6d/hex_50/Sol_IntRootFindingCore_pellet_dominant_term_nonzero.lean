-- Prove2me | solution 1 for IntRootFindingCore.pellet_dominant_term_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:54:44.970759+00:00
-- url     : https://prove2.me/submissions/123bc729-4fbe-44c2-984a-fe657e9cd388

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (L T : Int) (hdom : iabs T < iabs L) :
    L + T ≠ 0 := by
  intro hzero
  have hL : L = -T := by omega
  have habs : iabs L = iabs T := by
    rw [hL]; unfold iabs; split <;> split <;> omega
  omega
