-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:22:12.941314+00:00
-- url     : https://prove2.me/submissions/36bdcfd2-b844-4fe5-ad1b-c6276f0e913b

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (a : Int) : 0 ≤ a * a :=
  if h : 0 ≤ a then Int.mul_nonneg h h
  else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
