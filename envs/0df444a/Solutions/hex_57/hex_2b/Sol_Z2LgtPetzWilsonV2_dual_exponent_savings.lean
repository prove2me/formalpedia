-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.dual_exponent_savings
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:22:23.732906+00:00
-- url     : https://prove2.me/submissions/4af730a0-98a7-4779-97f8-25568eaf3295

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9
import Theorems.hex_00.hex_4b.Thm_Z2LgtPetzWilsonV2_ladder_euler_betti

open Z2LgtPetzWilsonV2

theorem solution (Lx Ly : Nat) :
    numLinks Lx Ly = numPlaquettes Lx Ly + (numVerts Lx Ly - 1) := by
  have h := ladder_euler_betti Lx Ly
  have hv : 1 ≤ numVerts Lx Ly := by
    unfold numVerts
    have h1 : 1 ≤ Lx + 1 := Nat.succ_le_succ (Nat.zero_le Lx)
    have h2 : 1 ≤ Ly + 1 := Nat.succ_le_succ (Nat.zero_le Ly)
    exact Nat.mul_le_mul h1 h2
  omega
