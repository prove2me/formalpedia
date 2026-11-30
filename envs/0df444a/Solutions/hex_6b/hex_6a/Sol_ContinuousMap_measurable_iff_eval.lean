-- Prove2me | solution 1 for ContinuousMap.measurable_iff_eval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:00.772546+00:00
-- url     : https://prove2.me/submissions/071e6c40-335e-4d97-a324-ac9d7fa9476f

import Definitions.hex_31.hex_e6.Def_SourceProof_7193d5e8dba28ccd11f2bc17
import Definitions.hex_93.hex_63.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_BorelSpace_ContinuousMap_F000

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

namespace TopologicalSpace
section P2MContinuousMapHelpers
open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

end P2MContinuousMapHelpers
end TopologicalSpace

open MeasurableSpace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

open ContinuousMap

variable [mY : MeasurableSpace Y] [BorelSpace Y]


theorem solution {Z : Type*} [MeasurableSpace Z] {g : Z → C(X, Y)} :
    Measurable g ↔ ∀ (x : X), Measurable fun a ↦ g a x := by
  first
  | exact Prove2MeSourceProof.h_7193d5e8dba28ccd11f2bc17
  | apply Prove2MeSourceProof.h_7193d5e8dba28ccd11f2bc17 <;> assumption
