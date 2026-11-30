-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.simplex_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:43.600714+00:00
-- url     : https://prove2.me/submissions/6b69b5e8-1c04-44f9-9e8c-b55a85a9eb29

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution (p d : Nat) :
    Finite (Simplex p d) :=
  inferInstance
end NRR.FoxNeuwirthOrderComplex
