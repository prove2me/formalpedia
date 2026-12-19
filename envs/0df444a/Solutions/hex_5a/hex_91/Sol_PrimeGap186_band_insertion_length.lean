-- Prove2me | solution 1 for PrimeGap186.band_insertion_length
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:27:17.809298+00:00
-- url     : https://prove2.me/submissions/ef4b6e26-199b-46a9-8336-7b76f4aec659

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set
open scoped ENNReal
open PrimeGap186
theorem solution (lo hi c z : ℝ) (hl : 0 < lo)
    (a : FiniteMeasure ℝ) :
    (∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
       (b : Measure ℝ) (Set.Ioc lo hi) *
         (if ((b + a).mass : ℝ) < z then (1:ℝ≥0∞) else 0)
      ∂((volume.restrict (Set.Ioc lo (min hi c))).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)))) =
    ENNReal.ofReal (min (min hi c) (z - (a.mass:ℝ)) - lo) := by
  let d := min hi c
  let r := z - (a.mass:ℝ)
  let μ := volume.restrict (Ioc lo d)
  let b := fun u : ℝ => weightedEmpirical 1 (fun _ => u)
  have he (u : ℝ) (s : Set ℝ) :
      (b u : Measure ℝ) s = ENNReal.ofReal u * Measure.dirac u s := by
    let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
    let w : FiniteMeasure ℝ := u.toNNReal • atom
    change ((↑(∑ _i : Fin 1, w)) : Measure ℝ) s = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul]
    rfl
  have hm (u : ℝ) (hu : 0 < u) : ((b u + a).mass:ℝ) = u + (a.mass:ℝ) := by
    have q (m : FiniteMeasure ℝ) : (m.mass:ℝ) = ((m:Measure ℝ) univ).toReal := by
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [q,FiniteMeasure.toMeasure_add,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),he,
      measure_univ,mul_one,ENNReal.toReal_ofReal hu.le,q a]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (show Measurable (fun u : ℝ => ENNReal.ofReal (1/u)) by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  trans ∫⁻ u, (Iio r).indicator (fun _ => (1:ℝ≥0∞)) u ∂μ
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have pos := hl.trans hu.1
    have mem : u ∈ Ioc lo hi := ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
    change ENNReal.ofReal (1/u) * ((b u : Measure ℝ) (Ioc lo hi) *
      (if ((b u + a).mass:ℝ) < z then 1 else 0)) = _
    rw [he,Measure.dirac_apply' _ measurableSet_Ioc,indicator_of_mem mem,Pi.one_apply,
      mul_one,hm u pos,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      one_div,inv_mul_cancel₀ pos.ne', ENNReal.ofReal_one,one_mul]
    by_cases h : u < r
    · rw [indicator_of_mem (show u ∈ Iio r from h),if_pos (lt_sub_iff_add_lt.mp h)]
    · rw [indicator_of_notMem (show u ∉ Iio r from h),if_neg (mt lt_sub_iff_add_lt.mpr h)]
  · rw [lintegral_indicator measurableSet_Iio, setLIntegral_one, Measure.restrict_apply measurableSet_Iio]
    apply le_antisymm
    · rw [← Real.volume_Ioc]
      exact measure_mono (show Iio r ∩ Ioc lo d ⊆ Ioc lo (min d r) from
        fun _ h => ⟨h.2.1,le_min h.2.2 (le_of_lt h.1)⟩)
    · rw [← Real.volume_Ioo]
      exact measure_mono (show Ioo lo (min d r) ⊆ Iio r ∩ Ioc lo d from
        fun _ h => ⟨h.2.trans_le (min_le_right _ _),h.1,h.2.le.trans (min_le_left _ _)⟩)
