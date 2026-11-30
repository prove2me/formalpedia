-- Prove2me | solution 1 for NRR.BarredPermutation.blockIndex_lt_of_rank_lt_of_not_sameBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:26:21.604504+00:00
-- url     : https://prove2.me/submissions/24fd3e47-04b0-4a6d-a838-0ebd925659d2

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Theorems.hex_68.hex_d9.Thm_NRR_BarredPermutation_blockIndex_mono

set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (c : BarredPermutation p) {i j : Fin p}
    (hij : (c.rank i).1 < (c.rank j).1)
    (hblock : ¬ c.SameBlock i j) :
    c.blockIndex i < c.blockIndex j := by
  have hle : c.blockIndex i ≤ c.blockIndex j :=
    c.blockIndex_mono (Nat.le_of_lt hij)
  exact lt_of_le_of_ne hle (by
    intro h
    exact hblock h)
end NRR.BarredPermutation
