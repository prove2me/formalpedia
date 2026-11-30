-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.combinedAssignment_upper_represents_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:25.798573+00:00
-- url     : https://prove2.me/submissions/6a84814e-7591-4155-bd7a-d480c3fa6a0a

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation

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
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (hb : RepresentsAtTime D K (vectorValue hp D b) 1) :
    RepresentsAtTime (combinedCells C D) K
      (vectorValue hp (combinedCells C D)
        (combinedAssignment C D a b hseam)) 1 := by
  rintro ⟨g, ⟨q, i⟩⟩ htime
  cases q with
  | inl q =>
      have hle := (C.vertex q i).time.2.2
      change (C.vertex q i).time.1 / 2 = 1 at htime
      exfalso
      linarith
  | inr q =>
      have hcomponent : (D.vertex q i).time.1 = 1 := by
        change (1 + (D.vertex q i).time.1) / 2 = 1 at htime
        linarith
      obtain ⟨r, w, hpnt, hval⟩ := hb (g, (q, i)) hcomponent
      refine ⟨r, w, ?_, ?_⟩
      · change (coverPoint hp D (g, (q, i))).spatial = _
        exact hpnt
      · change vectorValue hp D b (Quotient.mk _ (g, (q, i))) = _
        exact hval
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
