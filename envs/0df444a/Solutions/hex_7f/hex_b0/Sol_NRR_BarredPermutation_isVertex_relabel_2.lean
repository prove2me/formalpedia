-- Prove2me | solution 2 for NRR.BarredPermutation.isVertex_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:53.106079+00:00
-- url     : https://prove2.me/submissions/f51a48e6-759b-4588-8d1f-e5e1b805c6bf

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
    (c.relabel σ).IsVertex ↔ c.IsVertex := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
