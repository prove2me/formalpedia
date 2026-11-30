-- Prove2me | solution 1 for NRR.FoxNeuwirth.modP_orbit_top_cycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:33.726575+00:00
-- url     : https://prove2.me/submissions/caca910a-a5c8-4e16-a167-35bda68a304a

import Mathlib.Data.ZMod.Basic
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) :
    ∀ a : BarredPermutation p, ∀ s : ProperSplit p,
      (modPOrbitCycleData hp).boundaryCoefficient a s = 0 :=
  (modPOrbitCycleData hp).boundary_zero
end NRR.FoxNeuwirth
