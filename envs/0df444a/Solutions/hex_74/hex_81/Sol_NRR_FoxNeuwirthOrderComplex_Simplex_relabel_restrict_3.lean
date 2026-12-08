-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.Simplex.relabel_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:25.21103+00:00
-- url     : https://prove2.me/submissions/37c26735-b711-4ab3-910c-4d89a774c4b7

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
theorem solution
    (sigma : Equiv.Perm (Fin p))
    (s : Simplex p d) (f : FaceMap m d) :
    (s.restrict f).relabel sigma = (s.relabel sigma).restrict f := by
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
  | (try unfold s.restrict; try unfold relabel; try unfold sigma; first | rfl | omega | ring | norm_num | simp_all | grind)
