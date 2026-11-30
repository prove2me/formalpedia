-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedAssignment_upperFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:37.735446+00:00
-- url     : https://prove2.me/submissions/c6015b7d-59ac-4ebe-a4eb-52da2dce1981

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
variable {hp : Nat.Prime p}
variable
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
theorem _root_.solution
    (a : Assignment hp C)
    (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (G : Realization p → Fin p → Real)
    (hright : ∀ s : D.VertexSlot,
      (D.slotPoint s).time.1 = 1 →
        vectorValue hp D b (sampleVertex hp D s) = G (D.slotPoint s).spatial) :
    ∀ s : (combinedCells C D).VertexSlot,
      ((combinedCells C D).slotPoint s).time.1 = 1 →
        vectorValue hp (combinedCells C D) (combinedAssignment C D a b hseam)
            (sampleVertex hp (combinedCells C D) s) =
          G ((combinedCells C D).slotPoint s).spatial := by
  rintro ⟨q, i⟩ htime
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
      change vectorValue hp D b (sampleVertex hp D (q, i)) =
        G (D.slotPoint (q, i)).spatial
      exact hright (q, i) hcomponent
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
