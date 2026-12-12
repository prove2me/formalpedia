-- Prove2me | solution 1 for CernyMarkovCore.mul_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:36:05.222049+00:00
-- url     : https://prove2.me/submissions/a592d5d8-b5f1-4fe5-8997-ef5f53716484

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
