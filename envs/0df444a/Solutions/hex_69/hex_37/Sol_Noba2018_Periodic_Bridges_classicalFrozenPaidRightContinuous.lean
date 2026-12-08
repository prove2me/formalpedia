-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenPaidRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:59:32.463922+00:00
-- url     : https://prove2.me/submissions/8a40da18-80ea-4ea1-b9c9-6f22b64f461e

import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_2a.hex_1d.Thm_AvramDividend_Classical_avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

/-- At positive ruin the payable cumulative mass has no jump: its value on
the left converges to the actual left-continuous strategy evaluated there,
not to the right-limit strategy which would include a forbidden atom. -/
private theorem classicalRightLimitTendstoPrepayment
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by
  have hleft : Tendsto (fun s : ℝ≥0 => D s ω) (𝓝[<] t) (𝓝 (D t ω)) :=
    (hD.2.2.1 ω t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(tendsto_order.1 hleft).1 l hl] with s hs
    exact hs.trans_le (at_le_rightLimit D hD ω s)
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rightLimit_le_later D hD ω hs).trans_lt hu

/-- The frozen payment process is right-continuous at every time,
including the exact cut where it becomes constant. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ t : ℝ≥0) :
    ContinuousWithinAt (classicalFrozenPaid X D x ω θ) (Ici t) t := by
  by_cases ht : t < θ
  · have H := dividendStrategy_rightLimit_rightContinuous D hD ω t
    change Tendsto _ _ _
    rw [show classicalFrozenPaid X D x ω θ t = rightLimit D t ω from by
      simp only [classicalFrozenPaid,if_pos ht]]
    refine H.tendsto.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
    simp only [classicalFrozenPaid,if_pos (show s < θ from hs)]
  · change Tendsto _ _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : ¬ s < θ := not_lt_of_ge ((le_of_not_gt ht).trans (show t ≤ s from hs))
    simp only [classicalFrozenPaid,if_neg hs',if_neg ht]


