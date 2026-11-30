-- Prove2me | solution 1 for NRR.FiniteOrbitZeroCountModel.EndpointData.zeroCount_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:38:16.035651+00:00
-- url     : https://prove2.me/submissions/bec6f3d3-13da-4448-85f2-31bf3c9b8cfc

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Theorems.hex_50.hex_5e.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_ne_zero
import Theorems.hex_bc.hex_21.Thm_NRR_FiniteOrbitZeroCountModel_referenceCount_ne_zero

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {R : Type*} [CommRing R]
attribute [instance] FiniteIncidenceCycle.topCellFintype
attribute [instance] FiniteIncidenceCycle.topCellDecidableEq
attribute [instance] FiniteIncidenceCycle.facetFintype
attribute [instance] FiniteIncidenceCycle.facetDecidableEq
open NRR.FiniteOrbitZeroCountModel
variable {p : Nat} {hp : Nat.Prime p}
open NRR.FiniteOrbitZeroCountModel.EndpointData
namespace NRR.FiniteOrbitZeroCountModel.EndpointData
theorem _root_.solution
    {M : FiniteOrbitZeroCountModel hp} (D : M.EndpointData) :
    M.cycle.zeroCount D.index ≠ 0 := by
  change M.cycle.zeroCount
    (fun c => D.map.localZeroIndex (M.topSimplex c)) ≠ 0
  exact D.homotopy.zeroCount_ne_zero M.referenceCount_ne_zero
end NRR.FiniteOrbitZeroCountModel.EndpointData
