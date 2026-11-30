-- Prove2me | solution 1 for ProbabilityTheory.measure_all_infiniteAlt_u0027__p2m_b43ca625e69f
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:43:19.794616+00:00
-- url     : https://prove2.me/submissions/e61a25c5-a882-4382-837a-45e9e76646f1

import Theorems.hex_9e.hex_94.Thm_MeasureTheory_Martingale_integral_elementaryPredictableSet_indicator_eq_zero
import Theorems.hex_e5.hex_1c.Thm_MeasureTheory_Martingale_isRealQuasimartingale_BM8fd8dc52
import Theorems.hex_41.hex_72.Thm_MeasureTheory_StronglyAdapted_indexComap
import Theorems.hex_16.hex_65.Thm_MeasureTheory_Submartingale_integral_elementaryPredictableSet_indicator_le
import Theorems.hex_7f.hex_bd.Thm_MeasureTheory_Submartingale_isRealQuasimartingale
import Theorems.hex_37.hex_f0.Thm_MeasureTheory_Submartingale_setIntegral_sub_setIntegral_le
import Theorems.hex_55.hex_40.Thm_MeasureTheory_Submartingale_sum_setIntegral_sub_le_aux
import Theorems.hex_7b.hex_6f.Thm_MeasureTheory_exists_alternating_of_le_upcrossingsBefore_BM8fd8dc52
import Theorems.hex_2f.hex_09.Thm_MeasureTheory_hittingBtwn_congr
import Theorems.hex_28.hex_e3.Thm_MeasureTheory_hittingBtwn_self
import Theorems.hex_d6.hex_63.Thm_MeasureTheory_le_upcrossingsBefore_of_alternating_BM8fd8dc52
import Theorems.hex_19.hex_c9.Thm_MeasureTheory_lowerCrossingTime_congr
import Theorems.hex_ef.hex_3b.Thm_MeasureTheory_mul_upcrossingsBefore_le_sum_add_posPart_BM8fd8dc52
import Theorems.hex_cf.hex_cc.Thm_MeasureTheory_upcrossingStrat_congr
import Theorems.hex_f6.hex_82.Thm_MeasureTheory_upcrossingStrat_eq_zero_or_one_BM8fd8dc52
import Theorems.hex_b4.hex_1a.Thm_MeasureTheory_upcrossingsBefore_congr
import Theorems.hex_20.hex_a4.Thm_MeasureTheory_upcrossingsBefore_lt_of_exists_upcrossing_u0027__p2m_93b72155554b
import Theorems.hex_9b.hex_cb.Thm_MeasureTheory_upperCrossingTime_congr
import Theorems.hex_0e.hex_ed.Thm_ProbabilityTheory_IsRealQuasimartingale_integral_indicator_le_variationBound
import Theorems.hex_3a.hex_88.Thm_ProbabilityTheory_IsRealQuasimartingale_measurable
import Theorems.hex_f1.hex_ea.Thm_ProbabilityTheory_IsRealQuasimartingale_stronglyAdapted
import Theorems.hex_b0.hex_13.Thm_ProbabilityTheory_infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f
import Theorems.hex_94.hex_b1.Thm_ProbabilityTheory_measure_all_infiniteAlt
import Theorems.hex_f2.hex_4e.Thm_ProbabilityTheory_measure_all_infiniteAlt_u0027__u0027__p2m_aafbc60e1efd
import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

end Selection

/-! ### Maximal inequality along finite time sets -/

section Maximal

variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name

end Maximal

/-! ## Maximal inequality for countable sets -/



variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]

theorem solution [IsFiniteMeasure μ] [(atTop : Filter ι).IsCountablyGenerated]
    (hX : IsRealQuasimartingale 𝓕 X μ)
    (T : Set ι) (hT : T.Countable) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ q r, q < r → ω ∉ infiniteAlt T d X q r := by
  obtain ⟨u, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  suffices ∀ᵐ ω ∂μ, ∀ n, ∀ q r, q < r → ω ∉ infiniteAlt T (u n) X q r by
    filter_upwards [this] with ω hω d q r hqr
    obtain ⟨n, hn⟩ : ∃ n, d ≤ u n := (hu.2.eventually_ge_atTop d).exists
    specialize hω n q r hqr
    exact fun h_mem ↦ hω (ProbabilityTheory.infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f hn h_mem)
  rw [ae_all_iff]
  exact fun n ↦ ProbabilityTheory.measure_all_infiniteAlt_u0027__u0027__p2m_aafbc60e1efd hX T hT
