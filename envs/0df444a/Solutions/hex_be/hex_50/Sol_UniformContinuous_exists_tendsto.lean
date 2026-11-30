-- Prove2me | solution 1 for UniformContinuous.exists_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:46:58.621445+00:00
-- url     : https://prove2.me/submissions/3512467c-c84b-4218-b00f-cc50c3faf352

import Theorems.hex_96.hex_1d.Thm_Asymptotics_IsEquivalent_rpow_of_nonneg
import Theorems.hex_8d.hex_59.Thm_Dense_holderOnWith_extend_BM8fd8dc52
import Theorems.hex_f2.hex_ab.Thm_Dense_holderWith_extend_BM8fd8dc52
import Theorems.hex_44.hex_a7.Thm_HolderOnWith_holderOnWith_of_le_of_le
import Theorems.hex_9e.hex_47.Thm_HolderOnWith_mono_right
import Theorems.hex_66.hex_47.Thm_HolderOnWith_mono_right_u0027__p2m_c6dad7fb9f5b
import Theorems.hex_c9.hex_3c.Thm_HolderWith_HolderWith_of_le_of_le
import Theorems.hex_3f.hex_21.Thm_Measurable_of_edist_eq_zero
import Theorems.hex_eb.hex_c3.Thm_MemHolder_mono
import Theorems.hex_9d.hex_9e.Thm_MemHolder_mono_u0027__p2m_007295443398
import Theorems.hex_19.hex_8c.Thm_ProbabilityTheory_IsKolmogorovProcess_ae_iSup_rpow_edist_div_lt_top
import Theorems.hex_4d.hex_a6.Thm_ProbabilityTheory_IsLimitOfIndicator_indicatorProcess_BM8fd8dc52
import Theorems.hex_5c.hex_99.Thm_ProbabilityTheory_IsLimitOfIndicator_measurable_BM8fd8dc52
import Theorems.hex_2e.hex_de.Thm_ProbabilityTheory_IsLimitOfIndicator_measurable_edist
import Theorems.hex_c8.hex_0b.Thm_ProbabilityTheory_IsLimitOfIndicator_measurable_pair_BM8fd8dc52
import Theorems.hex_a6.hex_78.Thm_ProbabilityTheory_constL_lt_top_BM8fd8dc52
import Theorems.hex_f8.hex_97.Thm_ProbabilityTheory_countable_kolmogorov_chentsov
import Theorems.hex_b8.hex_53.Thm_ProbabilityTheory_finite_kolmogorov_chentsov_BM8fd8dc52
import Theorems.hex_3e.hex_fc.Thm_ProbabilityTheory_indicatorProcess_apply
import Theorems.hex_cb.hex_14.Thm_ProbabilityTheory_lintegral_div_edist_le_sum_integral_edist_le_BM8fd8dc52
import Theorems.hex_ac.hex_62.Thm_ProbabilityTheory_measurable_edist_indicatorProcess
import Theorems.hex_4b.hex_58.Thm_ProbabilityTheory_measurable_indicatorProcess
import Theorems.hex_fe.hex_fd.Thm_ProbabilityTheory_measurable_pair_indicatorProcess
import Theorems.hex_22.hex_24.Thm_ProbabilityTheory_measurable_pair_limUnder_comap
import Theorems.hex_7c.hex_42.Thm_ProbabilityTheory_measurable_pair_limUnder_indicatorProcess
import Theorems.hex_01.hex_a8.Thm_PseudoEMetricSpace_boundedSpace_toPseudoMetricSpace
import Theorems.hex_80.hex_63.Thm_Set_FiniteExhaustion_subset
import Theorems.hex_61.hex_57.Thm_edist_limUnder_const
import Theorems.hex_b5.hex_ec.Thm_edist_limUnder_prod_eq_zero
import Theorems.hex_7b.hex_20.Thm_eventually_nhdsGT
import Theorems.hex_9c.hex_50.Thm_indistinguishable_of_modification
import Theorems.hex_16.hex_7d.Thm_indistinguishable_of_modification_on
import Theorems.hex_38.hex_04.Thm_limUnder_prod
import Theorems.hex_28.hex_1e.Thm_measurable_limUnder_BM8fd8dc52
import Theorems.hex_c0.hex_4c.Thm_measurable_limUnder_of_exists_tendsto
import Theorems.hex_f7.hex_9b.Thm_measure_add_ge_le_add_measure_ge
import Theorems.hex_30.hex_fd.Thm_measure_add_ge_le_add_measure_ge_half
import Theorems.hex_37.hex_27.Thm_modification_of_indistinguishable
import Theorems.hex_5f.hex_d1.Thm_neBot_comap_nhds
import Theorems.hex_32.hex_1b.Thm_subset_closure_dense_inter
import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem solution {α β : Type*} [UniformSpace α] [FirstCountableTopology α]
    [UniformSpace β] [CompleteSpace β] {s : Set α}
    {f : s → β} (hf : UniformContinuous f) (a : α) (has : a ∈ closure s) :
    ∃ c, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 c) := by
  have (u : ℕ → s) (hu : Tendsto (fun n ↦ (u n : α)) atTop (𝓝 a)) :
      ∃ c, Tendsto (f ∘ u) atTop (𝓝 c) := by
    refine cauchySeq_tendsto_of_complete ?_
    refine hf.comp_cauchySeq ?_
    have h_cauchy := hu.cauchySeq
    rw [cauchySeq_iff] at h_cauchy
    rw [cauchySeq_iff, uniformity_subtype]
    simp only [mem_comap, ge_iff_le, forall_exists_index, and_imp] at h_cauchy ⊢
    intro V s hs hsV
    obtain ⟨N, hN⟩ := h_cauchy s hs
    exact ⟨N, fun k hNk l hNl ↦ hsV (hN k hNk l hNl)⟩
  choose c hc using this
  obtain ⟨u, hu⟩ : ∃ u : ℕ → s, Tendsto (fun n ↦ (u n : α)) atTop (𝓝 a) := by
    rw [mem_closure_iff_seq_limit] at has
    obtain ⟨u, hu⟩ := has
    exact ⟨fun n ↦ ⟨u n, hu.1 n⟩, hu.2⟩
  refine ⟨c u hu, ?_⟩
  refine tendsto_of_seq_tendsto fun v hv' ↦ ?_
  have hv : Tendsto (fun n ↦ (v n : α)) atTop (𝓝 a) := by rwa [tendsto_comap_iff] at hv'
  refine (hc u hu).congr_uniformity ?_
  change Tendsto ((fun p ↦ (f p.1, f p.2)) ∘ (fun n ↦ (u n, v n))) atTop (uniformity β)
  rw [UniformContinuous] at hf
  refine hf.comp ?_
  have hu' : Tendsto u atTop (comap Subtype.val (𝓝 a)) := by rwa [tendsto_comap_iff]
  have hv' : Tendsto v atTop (comap Subtype.val (𝓝 a)) := by rwa [tendsto_comap_iff]
  refine Tendsto.mono_right (hu'.prodMk hv') ?_
  rw [← Filter.comap_prodMap_prod, ← nhds_prod_eq, uniformity_subtype]
  refine comap_mono ?_
  exact nhds_le_uniformity a
