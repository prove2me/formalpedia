-- Prove2me | solution 1 for ProperDelayMajorization.weakMaj_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:16:24.829849+00:00
-- url     : https://prove2.me/submissions/a694ead9-c58e-4233-a37c-473d874217b5

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_c0.hex_c8.Thm_ProperDelayMajorization_prefixSum_add

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (m : Nat) {x1 y1 x2 y2 : List Int}
    (hx : x1.length = x2.length) (hy : y1.length = y2.length)
    (h1 : WeakMaj m x1 y1) (h2 : WeakMaj m x2 y2) :
    WeakMaj m (addList x1 x2) (addList y1 y2) := by
  intro r hr
  rw [prefixSum_add r x1 x2 hx, prefixSum_add r y1 y2 hy]
  have a := h1 r hr
  have b := h2 r hr
  omega
