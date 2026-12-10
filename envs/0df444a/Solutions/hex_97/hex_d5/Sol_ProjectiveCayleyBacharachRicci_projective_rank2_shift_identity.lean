-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.projective_rank2_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:02:03.226088+00:00
-- url     : https://prove2.me/submissions/00c065b9-38b8-4bcd-8eee-281856fdbf48

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (q l d : Int) :
    q = l ↔ q + (d - 1) * l = d * l := by
  constructor
  · intro hq
    grind
  · intro h
    have h1 : q + (d - 1) * l - (d - 1) * l = d * l - (d - 1) * l := by rw [h]
    have h2 : d * l - (d - 1) * l = l := by grind
    omega
