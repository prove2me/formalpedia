-- Prove2me | solution 1 for NRR.BarredPermutation.dualDimension_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:20:30.356286+00:00
-- url     : https://prove2.me/submissions/44868ca1-6470-47ac-86ad-c46caa333348

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Theorems.hex_89.hex_25.Thm_NRR_BarredPermutation_blockCount_eq

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (c : BarredPermutation p) (hp0 : 0 < p) :
    c.dualDimension = (p - 1) - c.bars.card := by
  rw [dualDimension, blockCount_eq c hp0]
  omega
end NRR.BarredPermutation
