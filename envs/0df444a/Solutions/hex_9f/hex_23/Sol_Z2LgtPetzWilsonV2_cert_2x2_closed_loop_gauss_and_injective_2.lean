-- Prove2me | solution 2 for Z2LgtPetzWilsonV2.cert_2x2_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:26:04.281513+00:00
-- url     : https://prove2.me/submissions/b0373eae-37af-4174-bd7c-200d7b52e50f

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution :
    (∀ s : Fin 16, ∀ v : Fin 9, starParity2x2 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask2x2 s1 = linkMask2x2 s2 → s1 = s2) := by
  decide
