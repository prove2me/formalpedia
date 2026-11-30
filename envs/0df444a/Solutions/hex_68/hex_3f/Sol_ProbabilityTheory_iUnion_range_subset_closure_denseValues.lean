-- Prove2me | solution 1 for ProbabilityTheory.iUnion_range_subset_closure_denseValues
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:22:47.046498+00:00
-- url     : https://prove2.me/submissions/444290eb-2ec5-4b89-a85c-f06a63aeef0d

import Definitions.hex_f1.hex_4f.Def_SourceProof_2fee4b6028f65d9160d58347
import Definitions.hex_ca.hex_76.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Càdlàg modification of martingales with values in a Banach space

We extend the construction of the càdlàg modification of a real quasimartingale (see the file
`BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification`) to martingales with values
in a Banach space `E`, which is not assumed to be separable.

## Main definitions

* `rightContModif X`: the right-continuous modification of `X`. It is strongly adapted if
  the filtration is right-continuous.
* `cadlagModif X`: the càdlàg modification of `X`. It is strongly adapted if the filtration
  is right-continuous and complete.

Those two processes are `rightContModifOf R X` and `cadlagModifOf R X` for the regularity family
`R = vectorRegularitySet (regularityTimes ι) X` (see `isRegularityFamily_vectorRegularitySet`).
The properties of the modifications which do not depend on the way the regularity family is built
are proved in the file `CadlagModification`.

## Main statements

* `isCadlag_cadlagModif`: the paths of `cadlagModif X` are càdlàg.
* `Martingale.rightContModif_ae_eq`, `Martingale.cadlagModif_ae_eq`: for a martingale
  `X` with respect to a right-continuous filtration, these processes are modifications of `X`.
* `Martingale.exists_isCadlag_modification`: a martingale with values in a Banach space, with
  respect to a right-continuous and complete filtration, has a modification which is a martingale
  with càdlàg paths.

-/


open MeasureTheory Filter
open scoped ENNReal Topology

section Pathwise

variable {α E : Type*} [NormedAddCommGroup E]

end Pathwise

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → E} {T : Set ι}

section TotallyBounded

variable [NormedSpace ℝ E] [CompleteSpace E]

variable [OrderBot ι]

end TotallyBounded

omit [LinearOrder ι] in
theorem solution (hT : T.Countable)
    (hX : ∀ t ∈ T, TopologicalSpace.IsSeparable (Set.range (X t))) :
    ⋃ t ∈ T, Set.range (X t) ⊆ closure (denseValues T X) := by
  first
  | exact Prove2MeSourceProof.h_2fee4b6028f65d9160d58347
  | apply Prove2MeSourceProof.h_2fee4b6028f65d9160d58347 <;> assumption
