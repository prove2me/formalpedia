-- Prove2me | solution 1 for ProbabilityTheory.exists_tendsto_indicatorProcess_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:46:29.275142+00:00
-- url     : https://prove2.me/submissions/2eefb250-f2b4-4c4b-88fd-88497b474af4

import Theorems.hex_96.hex_1d.Thm_Asymptotics_IsEquivalent_rpow_of_nonneg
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
import Theorems.hex_1c.hex_81.Thm_ProbabilityTheory_exists_tendsto_of_mem_holderSet
import Theorems.hex_b8.hex_53.Thm_ProbabilityTheory_finite_kolmogorov_chentsov_BM8fd8dc52
import Theorems.hex_3e.hex_fc.Thm_ProbabilityTheory_indicatorProcess_apply
import Theorems.hex_ff.hex_ee.Thm_ProbabilityTheory_isLimitOfIndicator_holderModification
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
import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology T] in
theorem solution
    (hT : HasCoveringExponent U c d) (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β)
    {T' : Set T} (hT'_dense : Dense T') (t : T) (htU : t ∈ U) (ω : Ω) :
    ∃ c, Tendsto (fun x : T' ↦ indicatorProcess X (holderSet X T' p β U) x ω)
      (comap Subtype.val (𝓝 t)) (𝓝 c) := by
  classical
  by_cases hω : ω ∈ holderSet X T' p β U
  · have : (fun x : T' ↦ indicatorProcess X (holderSet X T' p β U) x ω)
        =ᶠ[comap Subtype.val (𝓝 t)] (fun x : T' ↦ X x ω) := by
      suffices ∀ᶠ (x : T') in (comap Subtype.val (𝓝 t)), ↑x ∈ U by
        filter_upwards [this] with x hx
        simp [hω]
      simp only [eventually_comap, Subtype.forall]
      suffices ∀ᶠ b in 𝓝 t, b ∈ U by
        filter_upwards [this] with x hx
        rintro x' hx' rfl
        exact hx
      rw [eventually_mem_set]
      exact hU.mem_nhds htU
    simp_rw [tendsto_congr' this]
    exact exists_tendsto_of_mem_holderSet hT hU hX.p_pos hβ_pos
      hT'_dense hω t htU
  · simp only [indicatorProcess_apply, hω, ↓reduceIte]
    exact ⟨hE.some, tendsto_const_nhds⟩
