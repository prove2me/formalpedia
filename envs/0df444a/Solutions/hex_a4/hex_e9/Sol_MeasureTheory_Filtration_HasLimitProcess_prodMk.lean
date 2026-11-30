-- Prove2me | solution 1 for MeasureTheory.Filtration.HasLimitProcess.prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:45:00.481187+00:00
-- url     : https://prove2.me/submissions/e929ec18-e935-4b34-9530-13cb2e5aaabb

import Theorems.hex_92.hex_7c.Thm_Filter_EventuallyEq_indist
import Theorems.hex_e2.hex_30.Thm_MeasureTheory_Filtration_HasLimitProcess_comp_u2082__p2m_304f28090581
import Theorems.hex_a9.hex_cb.Thm_ProbabilityTheory_Indistinguishable_ae_eq
import Theorems.hex_99.hex_f3.Thm_ProbabilityTheory_Indistinguishable_ae_eq_eval
import Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
import Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
import Theorems.hex_05.hex_12.Thm_ProbabilityTheory_Indistinguishable_prodMk
import Theorems.hex_54.hex_fe.Thm_ProbabilityTheory_Indistinguishable_refl
import Theorems.hex_28.hex_60.Thm_ProbabilityTheory_Indistinguishable_rfl
import Theorems.hex_fe.hex_08.Thm_ProbabilityTheory_Indistinguishable_symm
import Theorems.hex_12.hex_84.Thm_ProbabilityTheory_Indistinguishable_trans
import Definitions.hex_e6.hex_d3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F002

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Kexing Ying, Rémy Degenne
-/

/-!

# Limit of a stochastic process

Under certain assumptions, classical familes of processes such as martingales converge as time
goes to infinity, and several important properties of the process can be inferred from this limit,
so that it is useful to be able to refer to this limit via a definition.
This file thus provides a definition `𝓕.limitProcess X P`, which is the limit of the process `X`
under the measure `P` with an ambient filtration `𝓕`. This is defined for any `X : ι → Ω → E`,
but of course it only makes sense if `X` converges. Moreover, in concrete use cases, `X` will
be strongly adapted to the filtration `𝓕`, so that the limit will be `⨆ t, 𝓕 t`-strongly measurable.
Therefore we define `𝓕.limitProcess X P` to be a `⨆ t, 𝓕 t`-strongly measurable almost everywhere
limit if it exists, and `0` otherwise.

This definition is for example used to phrase the a.e. martingale convergence theorem
`Submartingale.ae_tendsto_limitProcess` where an L¹-bounded submartingale `X` adapted to `𝓕`
converges to `limitProcess X 𝓕 P` `P`-almost everywhere.

In this file we provide the definition and prove basic preservation properties of the limit
under continuous maps.

Because several properties often rely on the fact that the limit exists, we also define a predicate
`HasLimitProcess X 𝓕 P` which states that `X` does converge `P`-almost surely towards a
`⨆ t, 𝓕 t`-strongly measurable function.

-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

open MeasureTheory.Filtration

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
  [TopologicalSpace F] [TopologicalSpace G] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {Z : ι → Ω → F} {g : Ω → E}



/-! ### `HasLimitProcess` predicate -/

theorem solution (hX : HasLimitProcess X 𝓕 P) (hZ : HasLimitProcess Z 𝓕 P) :
    HasLimitProcess (fun t ω ↦ (X t ω, Z t ω)) 𝓕 P :=
  (MeasureTheory.Filtration.HasLimitProcess.comp_u2082__p2m_304f28090581 hX) hZ continuous_id
