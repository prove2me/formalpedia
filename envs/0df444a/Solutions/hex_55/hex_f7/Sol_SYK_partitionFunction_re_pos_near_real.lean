-- Prove2me | solution 1 for SYK.partitionFunction_re_pos_near_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:36.312331+00:00
-- url     : https://prove2.me/submissions/e53604b6-260b-4c59-bd11-497a53563cde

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
public import Theorems.hex_b8.hex_3a.Thm_SYK_partitionFunction_re_pos_real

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
      0 < (partitionFunction z H).re := by
  have hcont : Continuous (fun z : ℂ ↦ (partitionFunction z H).re) :=
    Complex.continuous_re.comp (partitionFunction_differentiable H).continuous
  have hopen : IsOpen {z : ℂ | 0 < (partitionFunction z H).re} :=
    isOpen_lt continuous_const hcont
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (partitionFunction_re_pos_real β hH))
  exact ⟨ε, hε, fun z hz ↦ hball (Metric.mem_ball.mpr hz)⟩
end SYK
