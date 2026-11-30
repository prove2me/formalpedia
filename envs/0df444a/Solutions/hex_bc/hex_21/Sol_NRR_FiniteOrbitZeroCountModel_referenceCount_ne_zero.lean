-- Prove2me | solution 1 for NRR.FiniteOrbitZeroCountModel.referenceCount_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:35:54.013136+00:00
-- url     : https://prove2.me/submissions/4a65fbb2-4d27-4590-886a-92759730ed3b

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Theorems.hex_86.hex_8b.Thm_NRR_FoxNeuwirth_referenceSignedOrbitCount_ne_zero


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
namespace NRR.FiniteOrbitZeroCountModel
theorem _root_.solution (M : FiniteOrbitZeroCountModel hp) :
    M.cycle.zeroCount M.referenceIndex ≠ 0 := by
  rw [M.referenceCount_eq]
  exact FoxNeuwirth.referenceSignedOrbitCount_ne_zero hp
end NRR.FiniteOrbitZeroCountModel
