-- Prove2me | solution 1 for NRR.EMP.augmentedAreaDeviation_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:52:18.389865+00:00
-- url     : https://prove2.me/submissions/a231047a-f269-45a3-897c-5e01b6165d3d

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
variable {n : Nat}
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE n) (i : Fin n) :
    augmentedAreaDeviation K s hn hs w i =
      areaDeviation K s (normalizeWeight fun j => w j) i +
        weightMean (fun j => w j) := rfl
end NRR.EMP
