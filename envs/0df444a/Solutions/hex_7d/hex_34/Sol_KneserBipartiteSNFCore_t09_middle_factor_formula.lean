-- Prove2me | solution 1 for KneserBipartiteSNFCore.t09_middle_factor_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:23:35.578406+00:00
-- url     : https://prove2.me/submissions/311a0b56-b363-4322-834b-7089ad41dbf4

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution (n : Nat) (hn : n >= 6) :
    2 * n - 8 = 2 * (n - 4) := by omega
