-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Realization.chainSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:24:41.308559+00:00
-- url     : https://prove2.me/submissions/14a92e7b-2ac2-4df4-ac78-74003c1e4b15

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization
namespace NRR.FoxNeuwirthOrderComplex.Realization
theorem _root_.solution (x : Realization p) :
    ChainSupported x :=
  x.2.2.2
end NRR.FoxNeuwirthOrderComplex.Realization
