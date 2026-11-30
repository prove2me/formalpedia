-- Prove2me | solution 1 for MeasureTheory.Filtration.memLp_limitProcess_of_eLpNorm_bdd_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:55:41.120384+00:00
-- url     : https://prove2.me/submissions/9a812201-0e23-4e78-b1fe-757ef4f79c15

import Theorems.hex_92.hex_7c.Thm_Filter_EventuallyEq_indist
import Theorems.hex_5b.hex_c3.Thm_MeasureTheory_Filtration_limitProcess_prodMk
import Theorems.hex_49.hex_98.Thm_MeasureTheory_Filtration_limitProcess_source_definition
import Theorems.hex_a9.hex_cb.Thm_ProbabilityTheory_Indistinguishable_ae_eq
import Theorems.hex_99.hex_f3.Thm_ProbabilityTheory_Indistinguishable_ae_eq_eval
import Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
import Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
import Theorems.hex_05.hex_12.Thm_ProbabilityTheory_Indistinguishable_prodMk
import Theorems.hex_54.hex_fe.Thm_ProbabilityTheory_Indistinguishable_refl
import Theorems.hex_28.hex_60.Thm_ProbabilityTheory_Indistinguishable_rfl
import Theorems.hex_fe.hex_08.Thm_ProbabilityTheory_Indistinguishable_symm
import Theorems.hex_12.hex_84.Thm_ProbabilityTheory_Indistinguishable_trans
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Mathlib.Probability.Process.Filtration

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

section Preserved

variable [IsDirectedOrder ι] [Nonempty ι]

section Basic

variable [T2Space E] [Zero E]

end Basic

section Maps

variable {F G : Type*} [Zero F] [TopologicalSpace F] [Zero G] [TopologicalSpace G]

variable [T2Space E] [T2Space F]

end Maps

end Preserved


theorem solution {R : ℝ≥0} {p : ℝ≥0∞} {F : Type*} [SeminormedAddGroup F]
    {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} (hfm : ∀ n, AEStronglyMeasurable (X n) P)
    (hbdd : ∀ n, eLpNorm (X n) p P ≤ R) : MemLp (limitProcess X 𝓕 P) p P := by
  rw [limitProcess_source_definition]
  split_ifs with h
  · refine ⟨StronglyMeasurable.aestronglyMeasurable
      (h.choose_spec.1.mono (iSup_le 𝓕.le)), ?_⟩
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hfm _ h.choose_spec.2).trans_lt ?_
    refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_top : (R : ℝ≥0∞) < ∞)
    simp_rw [liminf_eq, eventually_atTop]
    exact sSup_le fun b ⟨a, ha⟩ ↦ (ha a le_rfl).trans (hbdd _)
  · refine ⟨aestronglyMeasurable_zero, ?_⟩
    by_cases hp0 : p = 0
    · rw [hp0, eLpNorm_exponent_zero]
      exact ENNReal.zero_lt_top
    by_cases hpt : p = ∞
    · rw [hpt, eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
      simp only [Pi.zero_apply, enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero]
      change essSup (fun _ : Ω ↦ (⊥ : ℝ≥0∞)) P < ∞
      rw [essSup_const_bot]
      exact ENNReal.zero_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
    simp [Pi.zero_apply, enorm_eq_nnnorm, ENNReal.toReal_pos hp0 hpt]
