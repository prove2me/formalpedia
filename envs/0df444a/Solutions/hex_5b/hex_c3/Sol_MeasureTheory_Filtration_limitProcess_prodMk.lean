-- Prove2me | solution 1 for MeasureTheory.Filtration.limitProcess_prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:45:13.190662+00:00
-- url     : https://prove2.me/submissions/913c685a-a208-4c0c-880c-16091934f92f

import Theorems.hex_92.hex_7c.Thm_Filter_EventuallyEq_indist
import Theorems.hex_b5.hex_d6.Thm_MeasureTheory_Filtration_HasLimitProcess_limitProcess_comp_u2082__p2m_02b54ac79073
import Theorems.hex_a9.hex_cb.Thm_ProbabilityTheory_Indistinguishable_ae_eq
import Theorems.hex_99.hex_f3.Thm_ProbabilityTheory_Indistinguishable_ae_eq_eval
import Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
import Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
import Theorems.hex_05.hex_12.Thm_ProbabilityTheory_Indistinguishable_prodMk
import Theorems.hex_54.hex_fe.Thm_ProbabilityTheory_Indistinguishable_refl
import Theorems.hex_28.hex_60.Thm_ProbabilityTheory_Indistinguishable_rfl
import Theorems.hex_fe.hex_08.Thm_ProbabilityTheory_Indistinguishable_symm
import Theorems.hex_12.hex_84.Thm_ProbabilityTheory_Indistinguishable_trans
import Definitions.hex_9f.hex_a1.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F004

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

section HasLimitProcess

/-! ### `HasLimitProcess` predicate -/

end HasLimitProcess



/-! ### The limit of a process -/

section Def

variable [Zero E]

end Def



variable [IsDirectedOrder ι] [Nonempty ι]

section Basic

variable [T2Space E] [Zero E]

end Basic



variable {F G : Type*} [Zero F] [TopologicalSpace F] [Zero G] [TopologicalSpace G]

variable [T2Space E] [T2Space F]

theorem solution [Zero E] (hX : HasLimitProcess X 𝓕 P) (hY : HasLimitProcess Y 𝓕 P) :
    𝓕.limitProcess (fun t ω ↦ (X t ω, Y t ω)) P =ᵐ[P]
      fun ω ↦ (𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω) :=
  (MeasureTheory.Filtration.HasLimitProcess.limitProcess_comp_u2082__p2m_02b54ac79073 (f := fun x y ↦ (x, y)) continuous_id hX) hY
