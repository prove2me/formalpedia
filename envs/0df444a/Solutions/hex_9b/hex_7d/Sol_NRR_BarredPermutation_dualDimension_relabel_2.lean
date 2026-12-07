-- Prove2me | solution 2 for NRR.BarredPermutation.dualDimension_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:20.22086+00:00
-- url     : https://prove2.me/submissions/5020487e-1859-4041-9556-e195a56efeb0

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
    (c.relabel σ).dualDimension = c.dualDimension := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
