-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.combinedAssignment_represents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:20.311711+00:00
-- url     : https://prove2.me/submissions/7962e001-74c7-4b2c-a8e4-485bda6b47d1

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
import Theorems.hex_6a.hex_2d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ChartMapCollarRepresentation_combinedGlobalVector_represents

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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
variable {p N A B M L : Nat}
variable {hp : Nat.Prime p}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
theorem _root_.solution
    {N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
    (K : ChartMap hp N)
    (a : Assignment hp C) (b : Assignment hp D)
    (ha : Represents C K (vectorValue hp C a))
    (hb : Represents D K (vectorValue hp D b)) :
    Represents (combinedCells C D) K
      (vectorValue hp (combinedCells C D)
        (combinedAssignment C D a b
          (seamCompatible C D K (vectorValue hp C a) (vectorValue hp D b) ha hb))) := by
  change Represents (combinedCells C D) K
    (combinedGlobalVector C D (vectorValue hp C a) (vectorValue hp D b)
      (seamCompatible C D K (vectorValue hp C a) (vectorValue hp D b) ha hb))
  exact combinedGlobalVector_represents C D K
    (vectorValue hp C a) (vectorValue hp D b) ha hb
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
