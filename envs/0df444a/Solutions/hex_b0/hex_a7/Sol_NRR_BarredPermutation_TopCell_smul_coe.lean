-- Prove2me | solution 1 for NRR.BarredPermutation.TopCell.smul_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:17:29.315602+00:00
-- url     : https://prove2.me/submissions/9532a9bf-0851-46a0-a6b9-991f51d27308

import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells

set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
open NRR.BarredPermutation.TopCell
namespace NRR.BarredPermutation.TopCell
theorem _root_.solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (c : TopCell p) :
    (g • c : TopCell p).1 = g • c.1 :=
  rfl
end NRR.BarredPermutation.TopCell
