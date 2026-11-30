-- Prove2me | solution 1 for LiCriterion.exists_increasing_finite_cover_of_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:03.111163+00:00
-- url     : https://prove2.me/submissions/753d606d-7fb8-4f60-b159-54771de1b2e9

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



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (α : Type*) [Countable α] :
    ∃ (T : ℕ → Finset α), Monotone T ∧ (⋃ n, (T n : Set α)) = Set.univ := by
  classical
  by_cases h : Nonempty α
  · have := h
    obtain ⟨default⟩ := h
    let s_countable : (Set.univ : Set α).Countable := Set.to_countable _
    let enum := Set.enumerateCountable s_countable default
    refine ⟨fun n => Finset.image (fun k => enum k) (Finset.range n), ?_, ?_⟩
    · intro n m hnm
      exact Finset.image_subset_image (Finset.range_mono hnm)
    · ext x
      simp only [Set.mem_iUnion, Finset.coe_image, Finset.coe_range, Set.mem_univ, iff_true]
      have : x ∈ Set.range enum := by
        have subset := Set.subset_range_enumerate s_countable default
        exact subset (Set.mem_univ x)
      obtain ⟨k, hk⟩ := this
      refine ⟨k + 1, ?_⟩
      exact ⟨k, Nat.lt_succ_self k, hk⟩
  · refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro n m _
      exact Finset.empty_subset _
    · rw [not_nonempty_iff] at h
      simp [Set.eq_empty_of_isEmpty]
end LiCriterion
