-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.firstCutLabels_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:46:58.079446+00:00
-- url     : https://prove2.me/submissions/69737b09-eb84-4995-b3b9-807980a1ab46

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode

set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p) (z : Code p) :
    firstCutLeftLabel hp z ≠ firstCutRightLabel hp z := by
  intro h
  unfold firstCutLeftLabel firstCutRightLabel at h
  exact (ne_of_lt Fin.castSucc_lt_succ)
    ((ePp hp).injective (z.bottom.symm.injective h))
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
