-- Prove2me | solution 2 for NRR.BarredPermutation.TopCell.smul_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.329949+00:00
-- url     : https://prove2.me/submissions/7caad532-02e8-4f83-b989-62301accd3ee

import Mathlib
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
open NRR.BarredPermutation.TopCell
theorem solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (c : TopCell p) :
    (g • c : TopCell p).1 = g • c.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold TopCell; first | rfl | simp_all | ring | omega | grind | aesop)
