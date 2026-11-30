-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Realization.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:24:09.236154+00:00
-- url     : https://prove2.me/submissions/8ed68502-6fa8-4f0a-adad-8c1e411b0ae4

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex

set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization
namespace NRR.FoxNeuwirthOrderComplex.Realization
theorem _root_.solution (x : Realization p) (c : BarredPermutation p) :
    0 ≤ x c :=
  x.2.1 c
end NRR.FoxNeuwirthOrderComplex.Realization
