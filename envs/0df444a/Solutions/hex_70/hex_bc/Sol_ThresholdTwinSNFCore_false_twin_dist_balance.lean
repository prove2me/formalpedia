-- Prove2me | solution 1 for ThresholdTwinSNFCore.false_twin_dist_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:43:30.140799+00:00
-- url     : https://prove2.me/submissions/03743184-6c5d-4ccc-bc8d-eabab9957178

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (m : Int) :
    2 * (m - 1) + 2 = 2 * m := by omega
