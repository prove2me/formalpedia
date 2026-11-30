-- Prove2me | solution 1 for SYK.partitionFunction_has_deriv_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:54.564408+00:00
-- url     : https://prove2.me/submissions/c7f2eed6-941f-4f5a-97b3-3d634e449e56

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution (H : Matrix d d ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ partitionFunction w H)
      (-Matrix.trace (H * gibbsOperator z H)) z := by
  have hexp := hasDerivAt_exp_smul_const' (-H) z
  have htrace :=
    (matrixTraceCLMComplex (d := d)).hasFDerivAt.comp_hasDerivAt z hexp
  change HasDerivAt
    (fun w : ℂ ↦ Matrix.trace (NormedSpace.exp (w • -H)))
    (Matrix.trace (-H * NormedSpace.exp (z • -H))) z at htrace
  convert htrace using 1 <;> simp [partitionFunction, gibbsOperator]
end SYK
