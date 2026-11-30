-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:02.134033+00:00
-- url     : https://prove2.me/submissions/d820da32-1692-4e3d-9b76-5d032999118c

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
theorem _root_.solution
    (HPL : StableHomotopyInvarianceTheorem)
    (hp : Nat.Prime p) {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁) :
    stableObstructionValue hp F₀ = stableObstructionValue hp F₁ := by
  unfold stableObstructionValue
  exact HPL hp F₀ F₁ H
    (chosenStableApproximation hp F₀) (chosenStableApproximation hp F₁)
end NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
