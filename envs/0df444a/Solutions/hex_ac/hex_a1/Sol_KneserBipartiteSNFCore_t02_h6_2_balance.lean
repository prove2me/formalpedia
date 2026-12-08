-- Prove2me | solution 1 for KneserBipartiteSNFCore.t02_h6_2_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:07:36.478265+00:00
-- url     : https://prove2.me/submissions/25dacc41-ae0d-4cf3-b01f-ef441774a80f

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution : k2Rank 6 + k2Nullity 6 = 2 * edgeCount 6 ∧ 2 + 14 + 4 + 1 + 9 = 30 := by decide
