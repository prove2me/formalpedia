-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Simplex.vertex_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:24:59.750072+00:00
-- url     : https://prove2.me/submissions/b3928f39-2c86-4fa4-ae6f-4f3a22fb324f

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Theorems.hex_4c.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_ProperFace_ne

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
namespace NRR.FoxNeuwirthOrderComplex.Simplex
theorem _root_.solution (s : Simplex p d) :
    Function.Injective s := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (s.properFace hlt).ne hij
  · exact (s.properFace hgt).ne hij.symm
end NRR.FoxNeuwirthOrderComplex.Simplex
