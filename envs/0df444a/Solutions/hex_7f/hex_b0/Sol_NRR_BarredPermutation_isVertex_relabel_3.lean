-- Prove2me | solution 3 for NRR.BarredPermutation.isVertex_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:41.261572+00:00
-- url     : https://prove2.me/submissions/1deca946-f129-466b-b0e4-61bb8e1cf741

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold c.relabel; try unfold IsVertex; try unfold c.IsVertex; first | tauto | simp_all | grind | aesop)
