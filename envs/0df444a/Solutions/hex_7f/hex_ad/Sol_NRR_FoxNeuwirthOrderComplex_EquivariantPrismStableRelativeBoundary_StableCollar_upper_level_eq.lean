-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollar.upper_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:01.422533+00:00
-- url     : https://prove2.me/submissions/f6a07516-9f16-4741-a5b9-c720552f4cf7

import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollar
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollar
theorem _root_.solution
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (C : StableCollar hp H A₀ A₁) :
    A₁.toRegularApproximation.level = C.N + C.L :=
  C.boundaryFixed.2.1
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollar
