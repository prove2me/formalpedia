-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.vectorValue_homotopyAssignment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:42.383132+00:00
-- url     : https://prove2.me/submissions/a424fd81-6100-44fb-8c5d-d84731388e0f

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (x : GlobalVertex hp N L) :
    vectorValue hp N L (homotopyAssignment hp N L H) x =
      H.map (CylinderPoint.toProd (globalPoint hp N L x)) := by
  funext j
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
