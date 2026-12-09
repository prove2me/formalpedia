-- Prove2me | solution 1 for ThresholdTwinSNFCore.seidel_continuant_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:40:54.812302+00:00
-- url     : https://prove2.me/submissions/e1b3c043-0e3a-42b6-ae76-dff36ec4a3ec

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (m1 s : Nat) (hm : 1 ≤ m1) :
    1 ≤ m1 * 1 + s := by omega
