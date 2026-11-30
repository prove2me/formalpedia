-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularTopCycle_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:29:56.483713+00:00
-- url     : https://prove2.me/submissions/17d58d77-37f0-4f63-9acd-b8df88ed3759

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (s : ProperSplit p) :
    (cellularTopCycle hp).boundaryCoefficient a s = 0 :=
  (cellularTopCycle hp).boundary_zero a s
end NRR.FoxNeuwirth
