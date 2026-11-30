-- Prove2me | solution 1 for JHolomorphic.eLpNorm_le_of_eq_clm_comp_conj
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T16:08:51.128062+00:00
-- url     : https://prove2.me/submissions/8689b253-1e99-4be1-972e-84af1cdf91b5

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
import Theorems.hex_71.hex_b0.Thm_JHolomorphic_measurePreserving_starRingEnd
import Theorems.hex_2d.hex_5c.Thm_JHolomorphic_volume_setOf_im_eq_zero
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Dynamics.Ergodic.MeasurePreserving



namespace JHolomorphic

open MeasureTheory Set
open scoped ENNReal

theorem eLpNorm_le_of_eq_clm_comp_conj_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (A : E →L[ℝ] E) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g (volume.restrict {z : ℂ | 0 < z.im}))
    (h₁ : ∀ z : ℂ, 0 < z.im → f z = g z)
    (h₂ : ∀ z : ℂ, z.im < 0 → f z = A (g ((starRingEnd ℂ) z))) :
    eLpNorm f p volume ≤ (1 + ‖A‖ₑ) * eLpNorm g p (volume.restrict {z : ℂ | 0 < z.im}) := by
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  set N : Set ℂ := {z : ℂ | z.im < 0} with hN
  have hHm : MeasurableSet H := measurableSet_lt measurable_const Complex.measurable_im
  have hNm : MeasurableSet N := measurableSet_lt Complex.measurable_im measurable_const
  have hax : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 volume_setOf_im_eq_zero
    filter_upwards [this] with z hz using hz
  have hsplit : f =ᵐ[volume] fun z => H.indicator f z + N.indicator f z := by
    filter_upwards [hax] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have : z ∉ H := fun h' => by simp [hH] at h'; linarith
      simp [indicator_of_notMem this, indicator_of_mem (show z ∈ N from h)]
    · have : z ∉ N := fun h' => by simp [hN] at h'; linarith
      simp [indicator_of_notMem this, indicator_of_mem (show z ∈ H from h)]
  have hup : eLpNorm (H.indicator f) p volume = eLpNorm g p (volume.restrict H) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hHm] with z hz using h₁ z hz
  have hpre : starRingEnd ℂ ⁻¹' H = N := by ext z; simp [hH, hN]
  have hmp : MeasurePreserving (starRingEnd ℂ) (volume.restrict N) (volume.restrict H) := by
    have := measurePreserving_starRingEnd.restrict_preimage hHm
    rwa [hpre] at this
  have hlo : eLpNorm (N.indicator f) p volume ≤ ‖A‖ₑ * eLpNorm g p (volume.restrict H) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hNm]
    calc eLpNorm f p (volume.restrict N)
        = eLpNorm (fun z => A (g ((starRingEnd ℂ) z))) p (volume.restrict N) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem hNm] with z hz using h₂ z hz
      _ ≤ ‖A‖₊ • eLpNorm (g ∘ starRingEnd ℂ) p (volume.restrict N) :=
          eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
            (Filter.Eventually.of_forall fun z => A.le_opNNNorm _) p
      _ = ‖A‖ₑ * eLpNorm g p (volume.restrict H) := by
          rw [eLpNorm_comp_measurePreserving hg hmp]; rfl
  calc eLpNorm f p volume
      = eLpNorm (fun z => H.indicator f z + N.indicator f z) p volume := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm (H.indicator f) p volume + eLpNorm (N.indicator f) p volume :=
        eLpNorm_add_le (hf.indicator hHm) (hf.indicator hNm) hp
    _ ≤ eLpNorm g p (volume.restrict H) + ‖A‖ₑ * eLpNorm g p (volume.restrict H) := by
        rw [hup]; gcongr
    _ = (1 + ‖A‖ₑ) * eLpNorm g p (volume.restrict H) := by ring

end JHolomorphic

open JHolomorphic

open MeasureTheory
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (A : E →L[ℝ] E) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g (volume.restrict {z : ℂ | 0 < z.im}))
    (h₁ : ∀ z : ℂ, 0 < z.im → f z = g z)
    (h₂ : ∀ z : ℂ, z.im < 0 → f z = A (g ((starRingEnd ℂ) z))) :
    eLpNorm f p volume ≤ (1 + ‖A‖ₑ) * eLpNorm g p (volume.restrict {z : ℂ | 0 < z.im}) :=
  eLpNorm_le_of_eq_clm_comp_conj_aux A hp hf hg h₁ h₂
