-- Prove2me | solution 3 for NRR.BarredPermutation.dualDimension_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:12.124783+00:00
-- url     : https://prove2.me/submissions/957610af-3ef8-4d0d-aec6-f5fcba4123aa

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold c.relabel; try unfold dualDimension; try unfold c.dualDimension; first | rfl | omega | ring | norm_num | simp_all | grind)
