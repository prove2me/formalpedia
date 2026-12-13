-- Prove2me | solution 1 for RefractedLevy2010.Bridges.predictablePrestate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:47:42.485467+00:00
-- url     : https://prove2.me/submissions/ecc9c002-fafb-44e3-8d05-337d59796163

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U) (hR : Regular U) :
    Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2) := by
  let Y (t : ℝ≥0) (ω : Ω) := Function.leftLim (fun s => U s ω) t
  have hYa : StronglyAdapted 𝓕 Y := by
    intro t
    by_cases ht : t = 0
    · subst t
      have he : Y 0 = U 0 := by
        funext ω
        exact leftLim_eq_of_isBot (fun s : ℝ≥0 => zero_le : IsBot (0 : ℝ≥0))
      rw [he]
      exact (hA 0).stronglyMeasurable
    · have hp : 0 < t := pos_iff_ne_zero.mpr ht
      obtain ⟨r,_,hr,hrlim⟩ := exists_seq_strictMono_tendsto' hp
      have hr' : Tendsto r atTop (𝓝[<] t) := tendsto_nhdsWithin_iff.mpr
        ⟨hrlim,Eventually.of_forall fun n => (hr n).2⟩
      haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
      have hm (n : ℕ) : Measurable[𝓕 t] (U (r n)) :=
        (hA (r n)).mono (𝓕.mono (hr n).2.le) le_rfl
      letI : MeasurableSpace Ω := 𝓕 t
      have H : Measurable (Y t) := by
        apply measurable_of_tendsto_metrizable (f := fun n => U (r n)) hm
        apply tendsto_pi_nhds.mpr
        intro ω
        obtain ⟨l,hl⟩ := hR.2.2 ω t hp
        simpa only [Y,leftLim_eq_of_tendsto hl,Function.comp_def] using hl.comp hr'
      exact H.stronglyMeasurable
  have hYc (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ω) (Iio t) t :=
    (AvramDividend.Classical.avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits _
      (hR.2.2 ω) t).mono Iio_subset_Iic_self
  have hYp := hYa.isStronglyPredictable_of_leftContinuous hYc
  have he (p : ℝ≥0 × Ω) : leftValue U p.1 p.2 = Y p.1 p.2 := by
    by_cases ht : p.1 = 0
    · obtain ⟨t,ω⟩ := p
      dsimp only at ht
      subst t
      dsimp only [Y]
      rw [leftValue,if_pos rfl,leftLim_eq_of_isBot (fun s : ℝ≥0 => zero_le : IsBot (0 : ℝ≥0))]
    · haveI : NeBot (𝓝[<] p.1) := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr ht⟩
      obtain ⟨l,hl⟩ := hR.2.2 p.2 p.1 (pos_iff_ne_zero.mpr ht)
      dsimp only [Y]
      rw [leftValue,if_neg ht,hl.liminf_eq,leftLim_eq_of_tendsto hl]
  rw [funext he]
  exact hYp.measurable
