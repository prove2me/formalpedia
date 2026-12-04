-- Prove2me | solution 1 for Kyprianou.Ch07.occupationTimeFiniteOfEventuallyOutsideV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:33:19.276641+00:00
-- url     : https://prove2.me/submissions/3cd751c5-68d6-4486-8b0e-be76e8276af8

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → Real) (a : Real) (w : Ω)
    (H : ∃ T : NNReal, ∀ t ≥ T, a ≤ |X t w|) :
    occupationTime X a w < ⊤ := by
  obtain ⟨T, hT⟩ := H
  unfold occupationTime
  calc
    _ ≤ ∫⁻ t in Ici (0 : Real), (Icc (0 : Real) (T : Real)).indicator 1 t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t h0
      by_cases h : |X t.toNNReal w| < a
      · have hu : t.toNNReal < T := lt_of_not_ge (fun ht => (not_le_of_gt h) (hT _ ht))
        have hco : ((t.toNNReal : NNReal) : Real) = t := Real.coe_toNNReal t h0
        have hh : ((t.toNNReal : NNReal) : Real) < (T : Real) := hu
        have ht : t ∈ Icc (0 : Real) (T : Real) := ⟨h0, (hco ▸ hh).le⟩
        simp [h, ht]
      · simp [h]
    _ < ⊤ := by
      rw [lintegral_indicator_one measurableSet_Icc,
        Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (fun _ ht => ht.1),
        Real.volume_Icc]
      exact ENNReal.ofReal_lt_top


