-- Prove2me | solution 1 for Immanant2QuotientRG.weight2_hook_collapse_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:12:45.59072+00:00
-- url     : https://prove2.me/submissions/3bc913f4-86d8-4552-a0cf-50770a3303d4

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s : Int) :
    (2 * s - 1) + (2 * s + 3) = 2 * (2 * s + 1) := by
  omega
