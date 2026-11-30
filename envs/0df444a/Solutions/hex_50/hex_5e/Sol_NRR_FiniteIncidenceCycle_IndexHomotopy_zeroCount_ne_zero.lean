-- Prove2me | solution 1 for NRR.FiniteIncidenceCycle.IndexHomotopy.zeroCount_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:13.017657+00:00
-- url     : https://prove2.me/submissions/5c6165a0-e6bd-4b62-824d-edee3c95526e

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Theorems.hex_69.hex_c7.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_eq

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {R : Type*} [CommRing R]
attribute [instance] FiniteIncidenceCycle.topCellFintype
attribute [instance] FiniteIncidenceCycle.topCellDecidableEq
attribute [instance] FiniteIncidenceCycle.facetFintype
attribute [instance] FiniteIncidenceCycle.facetDecidableEq
open NRR.FiniteIncidenceCycle
variable (C : FiniteIncidenceCycle R)
open NRR.FiniteIncidenceCycle.IndexHomotopy
variable {C : FiniteIncidenceCycle R}
variable {index₀ index₁ : C.TopCell → R}
namespace NRR.FiniteIncidenceCycle.IndexHomotopy
theorem _root_.solution
    (H : C.IndexHomotopy index₀ index₁)
    (h₀ : C.zeroCount index₀ ≠ 0) :
    C.zeroCount index₁ ≠ 0 := by
  rw [← H.zeroCount_eq]
  exact h₀
end NRR.FiniteIncidenceCycle.IndexHomotopy
