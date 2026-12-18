-- Prove2me | solution 1 for ScreeningFrontiers.density_type_dist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:02.082698+00:00
-- url     : https://prove2.me/submissions/b9a72e3d-bb75-4a98-a275-1219031f299e

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

theorem solution (tl th : ℝ) (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f) :
    IsTypeDistribution (Icc tl th) (densityMeasure tl th f) ∧
      densityMeasure tl th f (Icc tl th \ Ioo tl th) = 0 := by
  obtain ⟨htl, hfc, hfpos, hint⟩ := hf
  have hInt : IntegrableOn f (Icc tl th) := hfc.integrableOn_compact isCompact_Icc
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt, hint, ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hfpos t ht).le
  · unfold densityMeasure
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl]
    simp
  · unfold densityMeasure
    apply withDensity_absolutelyContinuous
    rw [Icc_sdiff_Ioo_same htl.le]
    apply Measure.restrict_le_self.absolutelyContinuous
    exact (Set.toFinite _).measure_zero _
