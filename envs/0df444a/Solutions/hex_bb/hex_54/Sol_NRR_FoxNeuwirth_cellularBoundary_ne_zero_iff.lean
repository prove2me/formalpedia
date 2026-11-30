-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularBoundary_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:34:08.886703+00:00
-- url     : https://prove2.me/submissions/224ef99c-6ae0-4662-b404-e8c564666b20

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Theorems.hex_d3.hex_85.Thm_NRR_FoxNeuwirth_signedIncidence_ne_zero_iff

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (a b : BarredPermutation p) :
    cellularBoundary b a ≠ 0 ↔ a.IsFacet b :=
  signedIncidence_ne_zero_iff a b
end NRR.FoxNeuwirth
