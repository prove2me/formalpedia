-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation.positive_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:49.599124+00:00
-- url     : https://prove2.me/submissions/e20c5577-e73c-4570-b388-f5f7fd0f3cd4

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation
theorem _root_.solution
    {hp : Nat.Prime p} {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F)
    (q : TopCell hp A.toRegularApproximation.level)
    (w : StandardSimplex (p - 1))
    (hdev : ∀ r : Fin (p - 1),
      value hp A.toRegularApproximation.level A.toRegularApproximation.map q w
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        value hp A.toRegularApproximation.level A.toRegularApproximation.map q w
          (ReferenceAffineOrbitCount.lastLabel hp))
    (hmean : 0 < coordinateMean hp.pos
      (value hp A.toRegularApproximation.level A.toRegularApproximation.map q w))
    (i : Fin p) :
    0 < w (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i) := by
  exact A.positiveRaySkeletonFree q w hdev hmean
    (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.StableRegularApproximation
