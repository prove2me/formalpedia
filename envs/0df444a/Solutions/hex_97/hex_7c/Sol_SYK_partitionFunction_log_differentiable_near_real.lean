-- Prove2me | solution 1 for SYK.partitionFunction_log_differentiable_near_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:08:26.233439+00:00
-- url     : https://prove2.me/submissions/56172a6b-ac90-43be-b4f4-4818215f749d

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
public import Theorems.hex_26.hex_ac.Thm_SYK_partitionFunction_differentiable
public import Theorems.hex_55.hex_f7.Thm_SYK_partitionFunction_re_pos_near_real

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
    ∃ ε : ℝ, 0 < ε ∧ DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.log (partitionFunction z H))
      (Metric.ball (β : ℂ) ε) := by
  obtain ⟨ε, hε, hpos⟩ := partitionFunction_re_pos_near_real β hH
  refine ⟨ε, hε, ?_⟩
  intro z hz
  have hslit : partitionFunction z H ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hpos z (Metric.mem_ball.mp hz)))
  exact ((Complex.differentiableAt_log hslit).comp z
    ((partitionFunction_differentiable H) z)).differentiableWithinAt
end SYK
