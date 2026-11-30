-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:23:38.657989+00:00
-- url     : https://prove2.me/submissions/c8e660bc-6925-40f7-8d91-09ea768260dd

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization
namespace NRR.FoxNeuwirthOrderComplex.Realization
theorem _root_.solution
    (c d : BarredPermutation p) :
    vertex c d = if d = c then 1 else 0 :=
  rfl
end NRR.FoxNeuwirthOrderComplex.Realization
