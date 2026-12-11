-- Prove2me | solution 2 for Z2LgtPetzWilsonV2.cert_4x1_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:26:32.745265+00:00
-- url     : https://prove2.me/submissions/406e088f-22ca-47a8-9a5d-19328c9d0b5e

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution :
    (∀ s : Fin 16, ∀ v : Fin 10, starParity4x1 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask4x1 s1 = linkMask4x1 s2 → s1 = s2) := by
  decide
