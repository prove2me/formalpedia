-- Prove2me | solution 1 for SYK.partitionFunction_mul_log_deriv_near_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:08:25.745598+00:00
-- url     : https://prove2.me/submissions/275de405-b5d6-4ef7-ab80-cf5c6b56ca73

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
public import Theorems.hex_8e.hex_ee.Thm_SYK_partitionFunction_mul_log_deriv
public import Theorems.hex_1e.hex_20.Thm_SYK_partitionFunction_ne_zero_near_real

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, dist z (β : ℂ) < ε →
      partitionFunction z H * logDeriv (fun w : ℂ ↦ partitionFunction w H) z =
        -Matrix.trace (H * gibbsOperator z H) := by
  obtain ⟨ε, hε, hzero⟩ := partitionFunction_ne_zero_near_real β hH
  exact ⟨ε, hε, fun z hz ↦ partitionFunction_mul_log_deriv H z (hzero z hz)⟩
end SYK
