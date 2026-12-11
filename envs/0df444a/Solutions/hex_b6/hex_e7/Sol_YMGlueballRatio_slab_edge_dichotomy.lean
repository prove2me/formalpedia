-- Prove2me | solution 1 for YMGlueballRatio.slab_edge_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:23:00.012225+00:00
-- url     : https://prove2.me/submissions/99f20713-ec47-4feb-a7ae-e0caaf306b04

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (v e : Nat) (hv : v >= 4) (hdeg : 2 * e >= 2 * v)
    (h4 : v = 4 -> e <= 4) (h5 : v = 5 -> e >= 6) : e = 4 \/ e >= 6 := by
  by_cases h4eq : v = 4
  · have hle := h4 h4eq; omega
  · by_cases h5eq : v = 5
    · have hge := h5 h5eq; omega
    · omega
