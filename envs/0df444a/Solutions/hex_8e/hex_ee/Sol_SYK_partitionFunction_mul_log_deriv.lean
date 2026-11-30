-- Prove2me | solution 1 for SYK.partitionFunction_mul_log_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:08.418285+00:00
-- url     : https://prove2.me/submissions/1e6253e2-f056-4d9b-bf00-20200576fd49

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
public import Theorems.hex_4d.hex_a9.Thm_SYK_partitionFunction_has_deriv_at

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution (H : Matrix d d ℂ) (z : ℂ)
    (hZ : partitionFunction z H ≠ 0) :
    partitionFunction z H * logDeriv (fun w : ℂ ↦ partitionFunction w H) z =
      -Matrix.trace (H * gibbsOperator z H) := by
  rw [logDeriv_apply, (partitionFunction_has_deriv_at H z).deriv]
  field_simp
end SYK
