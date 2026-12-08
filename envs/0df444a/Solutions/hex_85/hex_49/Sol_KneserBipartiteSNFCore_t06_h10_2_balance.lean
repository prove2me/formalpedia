-- Prove2me | solution 1 for KneserBipartiteSNFCore.t06_h10_2_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:16:45.968416+00:00
-- url     : https://prove2.me/submissions/3d116d7e-942e-4752-a46d-3ed948ff3a77

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution : k2Rank 10 + k2Nullity 10 = 2 * edgeCount 10 ∧ 2 + 44 + 8 + 1 + 35 = 90 := by decide
