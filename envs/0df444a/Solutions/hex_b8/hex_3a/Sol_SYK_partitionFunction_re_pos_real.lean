-- Prove2me | solution 1 for SYK.partitionFunction_re_pos_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:10.083994+00:00
-- url     : https://prove2.me/submissions/250c5ab8-7467-45b2-8188-226191a9e761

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
public import Theorems.hex_ed.hex_25.Thm_SYK_partitionFunction_pos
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
theorem _root_.solution [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    0 < (partitionFunction (β : ℂ) H).re := by
  by_cases hβ : 0 ≤ β
  · let γ : NNReal := ⟨β, hβ⟩
    have hγ : (γ : ℂ) = (β : ℂ) := by
      exact_mod_cast (show (γ : ℝ) = β by rfl)
    simpa [hγ] using (partitionFunction_pos γ hH)
  · let γ : NNReal := ⟨-β, le_of_lt (neg_pos.mpr (lt_of_not_ge hβ))⟩
    have hHneg : star (-H) = -H := by simp [hH]
    have hβeq : (γ : ℂ) = -(β : ℂ) := by
      exact_mod_cast (show (γ : ℝ) = -β by rfl)
    have heq : partitionFunction (β : ℂ) H =
        partitionFunction (γ : ℂ) (-H) := by
      rw [hβeq]
      simp [partitionFunction, gibbsOperator, smul_neg, neg_smul]
    rw [heq]
    exact partitionFunction_pos γ hHneg
end SYK
