-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:48.985717+00:00
-- url     : https://prove2.me/submissions/0aa22ff0-b227-4357-a938-1a66e1d97326

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
theorem solution
    (s : Simplex p d) (f : FaceMap m d) (g : FaceMap l m) :
    (s.restrict f).restrict g = s.restrict (f.comp g) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold s.restrict; try unfold restrict; try unfold f.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
