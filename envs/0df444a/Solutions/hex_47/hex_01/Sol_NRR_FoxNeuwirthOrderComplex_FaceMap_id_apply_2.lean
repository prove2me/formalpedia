-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:50:18.892483+00:00
-- url     : https://prove2.me/submissions/c66d8f80-9c90-4d9f-af1d-62879effa530

import Mathlib
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap
theorem solution (i : Fin (d + 1)) :
    id d i = i := by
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
