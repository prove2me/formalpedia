-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.geomSum_sub_rev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:28:21.176558+00:00
-- url     : https://prove2.me/submissions/dfaedff3-afd2-423d-b580-14a9d91176c3

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_cc.hex_f8.Thm_PEnergyVectorChromaticSharp_geomSum_mul_sub

open PEnergyVectorChromaticSharp

theorem solution (A s : Int) (n : Nat) : (s - A) * geomSum A s n = s ^ n - A ^ n := by
  have h := geomSum_mul_sub A s n
  have h1 : (s - A) * geomSum A s n = -((A - s) * geomSum A s n) := by
    simp only [Int.sub_mul]; omega
  rw [h1, h]; omega
