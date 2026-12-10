-- Prove2me | solution 1 for YmActionUniversality.all_24_action_comparisons_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:50:25.879691+00:00
-- url     : https://prove2.me/submissions/af2b0bae-1c5e-424e-b24f-d687dc17bf48

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution : allComparisons.all checkComparison = true := by decide +kernel
