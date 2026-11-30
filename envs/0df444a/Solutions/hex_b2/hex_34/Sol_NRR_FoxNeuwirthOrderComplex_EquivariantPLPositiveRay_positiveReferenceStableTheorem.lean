-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReferenceStableTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:23.971097+00:00
-- url     : https://prove2.me/submissions/57e7204e-2cf9-4444-9b13-4ecb6dac1552

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
variable {p : Nat}
open EquivariantCoordinateHomotopy
open EquivariantPrismStableRelativeBoundary
open RefinedAffineMap
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
theorem _root_.solution : PositiveReferenceStableTheorem := by
  intro p hp
  exact ⟨positiveReferenceStableData hp⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
