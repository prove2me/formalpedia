-- Prove2me | solution 2 for YmActionUniversality.all_24_action_comparisons_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:52:11.050705+00:00
-- url     : https://prove2.me/submissions/5bce5638-a190-4579-9478-f26e3cd69a7f

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution :
    allComparisons.all checkComparison = true := by
  decide
