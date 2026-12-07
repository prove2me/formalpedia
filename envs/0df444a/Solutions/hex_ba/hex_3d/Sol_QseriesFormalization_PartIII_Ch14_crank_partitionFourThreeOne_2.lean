-- Prove2me | solution 2 for QseriesFormalization.PartIII.Ch14.crank_partitionFourThreeOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:10.527112+00:00
-- url     : https://prove2.me/submissions/431a87dd-8cb1-450e-8c22-f377b46b78ff

import Definitions.hex_72.hex_3e.Def_QseriesFormalization_Chapter14
import Definitions.hex_0c.hex_ca.Def_QseriesFormalization_Chapter14_CrankN4
import Mathlib

/-!
# Chapter 14 — Crank hits all 5 residues mod 5 for partitions of 4

Companion file to `Chapter14.lean`.  Concretely verifies the n=4 case
of the Dyson-Garvan crank theorem: the 5 partitions of 4 have cranks

  [4]       crank = 4
  [3,1]     crank = 0
  [2,2]     crank = 2
  [2,1,1]   crank = -2
  [1,1,1,1] crank = -4

which mod 5 are `{4, 0, 2, 3, 1}`, i.e. all 5 residues mod 5 are hit
exactly once.  This is the combinatorial witness for `p(4) ≡ 0 (mod 5)`.

The full Dyson-Garvan theorem (`crank distributes evenly mod p over
partitions of `5n+4`/`7n+5`/`11n+6` for `p ∈ {5,7,11}`) is OPEN; this file
covers only the `n = 0`, `p = 5` case.
-/

open QseriesFormalization
open QseriesFormalization.PartIII
open QseriesFormalization.PartIII.Ch14

open Multiset

/-! ## Construct the three mid-crank partitions explicitly -/

/-! ## Compute cranks of the three mid partitions -/
theorem solution :
    crank partitionFourThreeOne = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
