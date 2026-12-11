-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.cert_2x2_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:25:05.779833+00:00
-- url     : https://prove2.me/submissions/5d9a7abc-c6cc-40eb-8b21-68b6f3ce7122

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution : (∀ s : Fin 16, ∀ v : Fin 9, starParity2x2 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask2x2 s1 = linkMask2x2 s2 → s1 = s2) := by decide +kernel
