-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.cert_4x1_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:25:04.7937+00:00
-- url     : https://prove2.me/submissions/07109da5-7c9c-4657-9ff5-a754b6afbe1e

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution : (∀ s : Fin 16, ∀ v : Fin 10, starParity4x1 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask4x1 s1 = linkMask4x1 s2 → s1 = s2) := by decide +kernel
