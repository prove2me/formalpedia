-- Prove2me | solution 1 for TopologicalSpace.IsTopologicalBasis.open_eq_sUnion_of_closure_subset
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:52:30.28858+00:00
-- url     : https://prove2.me/submissions/bfca11bc-8621-497f-abab-d716cb059e96

import Definitions.hex_18.hex_73.Def_SourceProof_c4bc685aba1b7980115d6b2e
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Rémy Degenne
-/

/-!
# A measurable space structure on the type of continuous maps

In this file we endow the type `C(X, Y)` of continuous maps from `X` to `Y` with the Borel
sigma-algebra coming from the compact-open topology. We show that, under some assumptions on
`X` and `Y`, this is equal to the restriction of the product sigma-algebra over `X → Y`. This
means that a function `g : Z → C(X, Y)` is measurable if and only if, for all `x : X`,
`z ↦ g z x` is measurable. We then use this to build a measurable equivalence between
`{f : X → Y // Continuous f}` and `C(X, Y)`.

## Main definition

* `MeasurableEquiv.continuousMapToFun X Y`: A measurable equivalence between
  `C(X, Y)` and `{f : X → Y // Continuous f}`.

## Main statements

* `borel_eq_iSup_comap_eval`: The sigma-algebra over `C(X, Y)` is the coarsest that makes
  the maps `f ↦ f x` measurable for all `x : X`.
* `measurable_iff_eval`: A function `g : Z → C(X, Y)` is measurable if and only if,
  for all `x : X`, `z ↦ g z x` is measurable.

## References

* <https://math.stackexchange.com/questions/4789531/when-does-the-borel-sigma-algebra-of-compact-convergence-coincide-with-the-pr>

## Tags

continuous map, sigma-algebra
-/


section P2MDirectedCover
open Set
variable {X : Type*} [TopologicalSpace X] {s : Set X}

end P2MDirectedCover

open TopologicalSpace

open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

theorem solution [RegularSpace α]
    (hB : IsTopologicalBasis B) {U : Set α} (hU : IsOpen U) :
    U = ⋃₀ {v | v ∈ B ∧ closure v ⊆ U} := by
  first
  | exact Prove2MeSourceProof.h_c4bc685aba1b7980115d6b2e
  | apply Prove2MeSourceProof.h_c4bc685aba1b7980115d6b2e <;> assumption
