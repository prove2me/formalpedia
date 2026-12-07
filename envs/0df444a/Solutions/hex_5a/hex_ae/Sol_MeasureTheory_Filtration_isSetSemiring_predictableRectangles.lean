-- Prove2me | solution 1 for MeasureTheory.Filtration.isSetSemiring_predictableRectangles
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:35:19.863815+00:00
-- url     : https://prove2.me/submissions/d7d8f324-8396-4d6a-95ab-42e010153e3f

import Batteries.Tactic.OpenPrivate
import Theorems.hex_e9.hex_d7.Thm_MeasureTheory_Filtration_Ioc_prod_mem_predictableRectangles
import Theorems.hex_8d.hex_75.Thm_MeasureTheory_Filtration_singletonBot_prod_mem_predictableRectangles
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004

open private disjoint_singletonBot_prod_Ioc_prod disjoint_Ioc_prod_Ioc_prod from Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Greg Neustroev, Shehzad Hathi
-/

/-!
# Progressively Measurable σ-algebra

This file defines the progressively measurable σ-algebra associated to a filtration, as well as the
notion of predictable processes. We prove that predictable processes are progressively measurable
and adapted. We also give an equivalent characterization of predictability for discrete processes.

## Main definitions

* `Filtration.rightCont`: The right continuation of a filtration.
* `Filtration.Predictable`: The predictable σ-algebra associated to a filtration.
* `Filtration.IsPredictable`: A process is predictable if it is measurable with respect to the
  predictable σ-algebra.

## Main results

* `Filtration.IsPredictable.progMeasurable`: A predictable process is progressively measurable.
* `Filtration.IsPredictable.measurable_succ`: `u` is a discrete predictable process iff
  `u (n + 1)` is `𝓕 n`-measurable and `u 0` is `𝓕 0`-measurable.
* `MeasureTheory.StronglyAdapted.isPredictable_of_leftContinuous`: A left-continuous adapted
  process is predictable if the index set is `DenselyOrdered`.

## Implementation note

To avoid requiring a `TopologicalSpace` instance on `ι` in the definition of `rightCont`,
we endow `ι` with the order topology `Preorder.topology` inside the definition.
Say you write a statement about `𝓕₊` which does not require a `TopologicalSpace` structure on `ι`,
but you wish to use a statement which requires a topology (such as `rightCont_def`).
Then you can endow `ι` with the order topology by writing
```lean
  letI := Preorder.topology ι
  haveI : OrderTopology ι := ⟨rfl⟩
```

## Notation

* Given a filtration `𝓕`, its right continuation is denoted `𝓕₊` (type `₊` with `;_+`).
-/


open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

namespace MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/- a 'rounded down' function is predictable -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [DenselyOrdered ι]

section StoppedProcess

variable [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι] [AddMonoid β]
  [ContinuousAdd β] {τ : Ω → WithTop ι}

end StoppedProcess

end MeasureTheory

open MeasureTheory.Filtration

section BackportFiltrationComplete
variable {ι Ω : Type*} {m : MeasurableSpace Ω}
section IsComplete

variable [Preorder ι] {𝓕 : Filtration ι m} {μ ν : Measure Ω}

end IsComplete

end BackportFiltrationComplete

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {E : Type*} [TopologicalSpace E] [PartialOrder ι]

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]


theorem solution (𝓕 : Filtration ι m) :
    IsSetSemiring 𝓕.predictableRectangles := {
  empty_mem := by
    simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
      (@MeasurableSet.empty Ω (𝓕 ⊥))
  inter_mem := by
    rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, hij, A, hA, rfl⟩)
      _ (⟨B, hB, rfl⟩ | ⟨i', j', hi'j', B, hB, rfl⟩)
    · rw [Set.prod_inter_prod]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (hA.inter hB)
    · rw [disjoint_singletonBot_prod_Ioc_prod.inter_eq]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))
    · rw [disjoint_singletonBot_prod_Ioc_prod.symm.inter_eq]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))
    · rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]
      exact Ioc_prod_mem_predictableRectangles 𝓕 _ _
        ((𝓕.mono le_sup_left _ hA).inter (𝓕.mono le_sup_right _ hB))
  sdiff_eq_sUnion' := by
    classical
    rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, hij, A, hA, rfl⟩)
      _ (⟨B, hB, rfl⟩ | ⟨i', j', hi'j', B, hB, rfl⟩)
    · refine ⟨{{⊥} ×ˢ (A \ B)}, ?_, by simp, ?_⟩
      · simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (hA.diff hB)
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        simp [Set.prod_sdiff_prod]
    · refine ⟨{{⊥} ×ˢ A}, ?_, by simp, ?_⟩
      · simpa using singletonBot_prod_mem_predictableRectangles 𝓕 hA
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        exact sdiff_eq_self_iff_disjoint.mpr disjoint_singletonBot_prod_Ioc_prod.symm
    · refine ⟨{Set.Ioc i j ×ˢ A}, ?_, by simp, ?_⟩
      · simpa using Ioc_prod_mem_predictableRectangles 𝓕 i j hA
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        exact sdiff_eq_self_iff_disjoint.mpr disjoint_singletonBot_prod_Ioc_prod
    · let R₁ := Set.Ioc i (min j i') ×ˢ A
      let R₂ := Set.Ioc (max i j') j ×ˢ A
      let R₃ := Set.Ioc (max i i') (min j j') ×ˢ (A \ B)
      refine ⟨{R₁, R₂, R₃}, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Ioc_prod_mem_predictableRectangles 𝓕 _ _ hA,
          Ioc_prod_mem_predictableRectangles 𝓕 _ _ (𝓕.mono (le_max_left i j') _ hA), ?_⟩
        exact Ioc_prod_mem_predictableRectangles 𝓕 _ _
          ((𝓕.mono (le_max_left i i') _ hA).diff (𝓕.mono (le_max_right i i') _ hB))
      · have h₁₂ : Disjoint R₁ R₂ :=
          disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j i').trans (hi'j'.le.trans (le_max_right i j')))
        have h₁₃ : Disjoint R₁ R₃ :=
          disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j i').trans (le_max_right i i'))
        have h₂₃ : Disjoint R₂ R₃ :=
          (disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j j').trans (le_max_right i j'))).symm
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
        refine ⟨⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩, ?_⟩
        · intro R hR _
          rw [Set.mem_singleton_iff] at hR
          subst R
          exact h₂₃
        · intro R hR _
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
          rcases hR with rfl | rfl
          · exact h₁₂
          · exact h₁₃
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
          Set.sUnion_singleton]
        ext ⟨t, ω⟩
        simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc, Set.mem_union, R₁, R₂, R₃]
        grind
}
