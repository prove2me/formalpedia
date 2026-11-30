-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:23:40.20533+00:00
-- url     : https://prove2.me/submissions/1a5291da-1f92-41a1-8975-0a2dd4f01b5e

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap
namespace NRR.FoxNeuwirthOrderComplex.FaceMap
theorem _root_.solution (i : Fin (d + 1)) :
    id d i = i :=
  rfl
end NRR.FoxNeuwirthOrderComplex.FaceMap
