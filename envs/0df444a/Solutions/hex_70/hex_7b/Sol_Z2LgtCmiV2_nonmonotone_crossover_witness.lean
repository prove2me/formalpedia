-- Prove2me | solution 1 for Z2LgtCmiV2.nonmonotone_crossover_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:10:47.367987+00:00
-- url     : https://prove2.me/submissions/9bb34cf5-6c40-4ff7-bd4c-00bdf98e923b

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution
    (g1 g2 g3 d1 d2 d3 s1 s2 s3 : Int)
    (_hg12 : g1 < g2) (_hg23 : g2 < g3)
    (hs12 : s1 < s2) (hs23 : s2 < s3)
    (hd12 : d1 > d2) (_hd23 : d2 < d3) :
    ¬ (d1 ≤ d2 ∧ d2 ≤ d3) ∧ (s1 < s2 ∧ s2 < s3) := by
  omega
