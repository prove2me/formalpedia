-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.avram_negative_triplet_exponent_eq_chapter_eight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:51:23.37476+00:00
-- url     : https://prove2.me/submissions/4fa89d68-12f6-4141-be1d-f85fa9a5163e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution (d σ β : ℝ)
    (ν : Measure ℝ) (hν : ν (Ici 0) = 0) :
    AvramDividend.Classical.laplaceExponent (-d) σ ν β =
      Kyprianou.Ch08.tripletLaplace d σ ν β := by
  have ha : ∀ᵐ z ∂ν, z < 0 := by
    rw [ae_iff]
    simpa only [not_lt, Set.Ici] using hν
  have hr : ν.restrict (Iio (0 : ℝ)) = ν := by
    exact Measure.restrict_eq_self_of_ae_mem ha
  unfold AvramDividend.Classical.laplaceExponent Kyprianou.Ch08.tripletLaplace
  rw [hr]
  congr 1
  apply integral_congr_ae
  filter_upwards [ha] with z hz
  have hU : z ∈ Ioo (-1 : ℝ) 1 ↔ -1 < z := by
    simp [hz.trans zero_lt_one]
  by_cases h : -1 < z
  · simp [Set.indicator_of_mem (hU.mpr h), h]
  · simp [Set.indicator_of_notMem (fun hz => h (hU.mp hz)),h]
