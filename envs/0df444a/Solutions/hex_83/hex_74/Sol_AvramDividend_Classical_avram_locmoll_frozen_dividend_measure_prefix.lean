-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_frozen_dividend_measure_prefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:36:56.124359+00:00
-- url     : https://prove2.me/submissions/43676267-7442-4559-aaa0-7bd4476b4f34

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_99.hex_64.Thm_AvramDividend_Classical_restricted_measure_eq_of_Ico_prefix_eq
import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Theorems.hex_60.hex_2a.Thm_AvramDividend_Classical_monotone_leftcontinuous_stieltjes_measure_Ico
import Theorems.hex_a9.hex_94.Thm_AvramDividend_Classical_dividendStrategy_real_extension_leftContinuous
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- The two Stieltjes measures agree on every half-open interval in the common prefix by the exact increment formula. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 𝓖 : Filtration ℝ≥0 mΩ)
    (D E : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hE : IsDividendStrategy 𝓖 E)
    (ω : Ω) (τ : ℝ≥0) (hEq : ∀ t ≤ τ, E t ω = D t ω) :
    (dividendMeasure E ω).restrict (Ico (0 : ℝ) (τ : ℝ)) =
      (dividendMeasure D ω).restrict (Ico (0 : ℝ) (τ : ℝ)) := by
  apply restricted_measure_eq_of_Ico_prefix_eq
  · rw [dividendMeasure_Ico_zero_eq_dividendValue E hE ω τ]
    exact ENNReal.ofReal_lt_top
  · intro a b ha hb
    by_cases hab : a ≤ b
    · have hb0 : 0 ≤ b := ha.trans hab
      have hta : a.toNNReal ≤ τ := by
        exact (Real.toNNReal_le_toNNReal (hab.trans hb)).trans_eq Real.toNNReal_coe
      have htb : b.toNNReal ≤ τ := by
        exact (Real.toNNReal_le_toNNReal hb).trans_eq Real.toNNReal_coe
      have hDm : Monotone (fun t : ℝ => D t.toNNReal ω) :=
        fun a b hab => hD.2.1 ω (Real.toNNReal_mono hab)
      have hEm : Monotone (fun t : ℝ => E t.toNNReal ω) :=
        fun a b hab => hE.2.1 ω (Real.toNNReal_mono hab)
      unfold dividendMeasure
      rw [dif_pos hEm,dif_pos hDm]
      rw [monotone_leftcontinuous_stieltjes_measure_Ico _ hEm
        (dividendStrategy_real_extension_leftContinuous E hE ω),
        monotone_leftcontinuous_stieltjes_measure_Ico _ hDm
        (dividendStrategy_real_extension_leftContinuous D hD ω),hEq _ hta,hEq _ htb]
    · rw [Ico_eq_empty_of_le (le_of_not_ge hab)]
      simp
