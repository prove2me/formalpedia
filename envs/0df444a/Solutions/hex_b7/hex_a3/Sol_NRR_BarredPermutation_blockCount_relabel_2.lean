-- Prove2me | solution 2 for NRR.BarredPermutation.blockCount_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:13.074407+00:00
-- url     : https://prove2.me/submissions/4bacf5af-edcc-41d5-bd80-5fe3e71a1128

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
theorem solution
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).blockCount = c.blockCount := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
