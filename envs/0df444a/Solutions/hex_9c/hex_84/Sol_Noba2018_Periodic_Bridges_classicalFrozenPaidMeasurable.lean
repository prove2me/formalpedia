-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenPaidMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:59.511271+00:00
-- url     : https://prove2.me/submissions/7de1a48e-6695-4757-8654-a9e2b3464d94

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

/-- The frozen payment process is measurable under jointly measurable
actual strategies; the latter follows from right-limit adaptation, right
continuity, and the exact reconstruction of D from the left limit. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (hD : IsDividendStrategy 𝓕 D)
    (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hτ : Measurable (ruinTime X x D)) :
    Measurable (fun z : ℝ≥0 × Ω => classicalFrozenPaid X D x z.2 (θ z.2) z.1) := by
  classical
  let A := fun t ω => rightLimit D t ω
  have hAd := dividendStrategy_rightLimit_adapted_rightCont D hD
  have hAR := dividendStrategy_rightLimit_rightContinuous D hD
  have hSect (t : ℝ≥0) : Measurable (A t) := (hAd t).mono (𝓕.rightCont.le t) le_rfl
  have hJoint := rightContinuous_measurable_sections_joint_evaluation A hSect hAR
  have hz : Measurable (fun ω : Ω => Function.leftLim (fun s : ℝ≥0 => A s ω) 0) := by
    simpa only [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from isBot_bot)] using hSect 0
  have hLeft := avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits A hJoint hz
    (fun ω t _ => ⟨D t ω,classicalRightLimitTendstoPrepayment D hD ω t⟩)
  have hDEq (z : ℝ≥0 × Ω) :
      D z.1 z.2 = if z.1 = 0 then 0 else
        Function.leftLim (fun s : ℝ≥0 => A s z.2) z.1 := by
    split_ifs with h
    · simpa only [h] using hD.1 z.2
    · haveI : (𝓝[<] z.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_of_ne_zero h⟩
      exact (leftLim_eq_of_tendsto
        (classicalRightLimitTendstoPrepayment D hD z.2 z.1)).symm
  have hDJoint : Measurable (fun z : ℝ≥0 × Ω => D z.1 z.2) := by
    have H : Measurable (fun z : ℝ≥0 × Ω => if z.1 = 0 then (0 : ℝ) else
        Function.leftLim (fun s : ℝ≥0 => A s z.2) z.1) := measurable_const.ite
      (measurableSet_eq_fun (measurable_fst : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0))
        (measurable_const (a := (0 : ℝ≥0)))) hLeft
    rw [show (fun z : ℝ≥0 × Ω => D z.1 z.2) = _ from funext hDEq]
    exact H
  have hClock : Measurable (fun z : ℝ≥0 × Ω => (θ z.2,z.2)) :=
    (hθ.comp measurable_snd).prodMk measurable_snd
  have hθ0 : MeasurableSet {z : ℝ≥0 × Ω | θ z.2 = 0 ∨ (θ z.2 : ℝ≥0∞) < ruinTime X x D z.2} := by
    exact (measurableSet_eq_fun (hθ.comp measurable_snd) measurable_const).union
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hθ.comp measurable_snd)) (hτ.comp measurable_snd))
  unfold classicalFrozenPaid
  exact hJoint.ite (measurableSet_lt measurable_fst (hθ.comp measurable_snd))
    ((hJoint.comp hClock).ite hθ0 (hDJoint.comp hClock))


