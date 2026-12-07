-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.Simplex.relabel_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:15.069769+00:00
-- url     : https://prove2.me/submissions/c6add930-507d-4e07-8a5a-31eae279c32f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
