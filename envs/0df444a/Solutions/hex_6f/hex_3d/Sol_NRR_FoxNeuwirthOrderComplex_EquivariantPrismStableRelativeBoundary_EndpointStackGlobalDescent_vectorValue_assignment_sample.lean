-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.vectorValue_assignment_sample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:37:18.674153+00:00
-- url     : https://prove2.me/submissions/6a0dffbd-9497-4e94-9e24-6a4853703d5b

import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_56.hex_8d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackGlobalDescent

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
noncomputable section
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepLastVertexCompatible hp A)
    (s : (Cells hp A.level).VertexSlot) :
    vectorValue hp (Cells hp A.level) (assignment hp A hcompat)
      (sampleVertex hp (Cells hp A.level) s) = selectedVector hp A s := by
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
