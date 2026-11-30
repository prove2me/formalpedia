-- Prove2me | solution 1 for NRR.BarredPermutation.TopCell.dimension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:22:45.73373+00:00
-- url     : https://prove2.me/submissions/c8d65898-1795-47a6-8a29-fdfd58932d9f

import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
import Theorems.hex_d8.hex_8c.Thm_NRR_BarredPermutation_dualDimension_top


set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
open NRR.BarredPermutation.TopCell
namespace NRR.BarredPermutation.TopCell
theorem _root_.solution
    (hp : Nat.Prime p) (c : TopCell p) :
    c.1.dualDimension = p - 1 :=
  BarredPermutation.dualDimension_top c.1 hp.pos c.2
end NRR.BarredPermutation.TopCell
