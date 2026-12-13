-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:49.646998+00:00
-- url     : https://prove2.me/submissions/d318639e-6d64-4f33-88dc-4b6878c7b055

import Mathlib
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization
theorem solution
    (c d : BarredPermutation p) :
    vertex c d = if d = c then 1 else 0 := by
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
  | (try unfold vertex; first | rfl | simp_all | ring | omega | grind | aesop)
