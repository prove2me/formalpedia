-- Prove2me | solution 1 for KneserBipartiteSNFCore.t04_h8_2_singular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:11:53.551016+00:00
-- url     : https://prove2.me/submissions/134a21f1-92bf-4fe8-b34e-64294b9c798f

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution : 2 + 26 + 6 + 1 + 21 = 56 ∧ edgeCount 8 - 7 = 21 := by decide
