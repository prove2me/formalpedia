-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:11.92769+00:00
-- url     : https://prove2.me/submissions/3825f10e-041a-4dcd-8f60-76340cc2563c

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Theorems.hex_43.hex_1f.Thm_UnitaryProducts_Corrector_frameCoeff_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution : frameBound 0 = 1 / 12 := by
  rw [frameBound, tsum_eq_single 0]
  · simpa only [pow_zero, mul_one] using frameCoeff_zero
  · intro n hn
    simp [zero_pow hn]
end UnitaryProducts.Corrector
