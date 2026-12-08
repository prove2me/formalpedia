-- Prove2me | solution 3 for NRR.BarredPermutation.blockCount_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:10.832264+00:00
-- url     : https://prove2.me/submissions/94ad0fec-fbd6-4de1-b8bc-72f88cca6558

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
  | (try unfold c.relabel; try unfold blockCount; try unfold c.blockCount; first | rfl | omega | ring | norm_num | simp_all | grind)
