-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:40.721486+00:00
-- url     : https://prove2.me/submissions/d86847b3-d26c-427a-bc1f-7f66b79a080b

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
