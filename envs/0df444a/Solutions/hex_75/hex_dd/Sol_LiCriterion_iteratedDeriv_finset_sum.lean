-- Prove2me | solution 1 for LiCriterion.iteratedDeriv_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:26:17.803804+00:00
-- url     : https://prove2.me/submissions/78241c86-9603-445e-9318-c35e08fb97d3

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma iteratedDeriv_zero_fun (n : ℕ) :
    iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) = (fun _ : ℂ => (0 : ℂ)) := by
  induction n with
  | zero =>
      funext x
      simp []
  | succ k hk =>
      funext x
      simp []
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    {ι : Type*} (T : Finset ι) (f : ι → ℂ → ℂ) (n : ℕ)
    (hC : ∀ i ∈ T, ContDiffAt ℂ n (f i) 0) :
    iteratedDeriv n (fun z : ℂ => ∑ i ∈ T, f i z) 0
      = ∑ i ∈ T, iteratedDeriv n (f i) 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    -- Base: the sum is the zero function
    have h0 := congrArg (fun g : ℂ → ℂ => g 0) (iteratedDeriv_zero_fun n)
    simp
  | @insert a U ha ih =>
    have hCa : ContDiffAt ℂ n (f a) 0 := hC a (by simp)
    have hCU : ContDiffAt ℂ n (fun z : ℂ => ∑ i ∈ U, f i z) 0 := by
      -- Finite sum of `C^n` functions is `C^n` at the point.
      refine (ContDiffAt.sum (s := U) (f := fun i x => f i x) (x := (0 : ℂ)) (n := n)) ?_
      intro i hi; exact hC i (by exact Finset.mem_insert_of_mem hi)
    have hAdd := iteratedDeriv_add (hf := hCa) (hg := hCU)
    have hsum : iteratedDeriv n (fun z : ℂ => ∑ i ∈ U, f i z) 0
          = ∑ i ∈ U, iteratedDeriv n (f i) 0 :=
      ih (by intro i hi; exact hC i (Finset.mem_insert_of_mem hi))
    -- Chain equalities to rewrite both sides
    have : iteratedDeriv n (fun z : ℂ => ∑ i ∈ insert a U, f i z) 0
          = iteratedDeriv n (fun z : ℂ => f a z + ∑ i ∈ U, f i z) 0 := by
                simp [Finset.sum_insert ha]
    calc
      iteratedDeriv n (fun z : ℂ => ∑ i ∈ insert a U, f i z) 0
          = iteratedDeriv n (fun z : ℂ => f a z + ∑ i ∈ U, f i z) 0 := this
      _ = iteratedDeriv n (f a) 0 + iteratedDeriv n (fun z : ℂ => ∑ i ∈ U, f i z) 0 := hAdd
      _ = iteratedDeriv n (f a) 0 + ∑ i ∈ U, iteratedDeriv n (f i) 0 := by simpa using hsum
    -- Turn the RHS into a sum over insert
    simp [Finset.sum_insert ha]
end LiCriterion
