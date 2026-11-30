-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialRestrictedPositiveOfStrictMonoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:51.646946+00:00
-- url     : https://prove2.me/submissions/a2e537b4-6c18-4dca-9950-fb2ce1b02e85

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w))
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) = U 0  := by
  have hzero : U 0 (Iic (0 : ℝ)) = 0 := by
    rw [(hPotential 0 le_rfl).2 _ measurableSet_Iic]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hpos : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ici 0)), 0 < t := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici,
        (ae_iff.mpr (by simp) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ici 0)), t ≠ 0)]
        with t ht hn
      exact lt_of_le_of_ne ht (Ne.symm hn)
    filter_upwards [hpos] with t ht
    have hz : P {w | (t.toNNReal : WithTop NNReal) < death w ∧
        Y t.toNNReal w ∈ Iic (0 : ℝ)} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hStrict)
      intro w hw hs
      have h := hs (Real.toNNReal_pos.mpr ht)
      change Y 0 w < Y t.toNNReal w at h
      rw [congrFun hKilled.1.1.start_zero w] at h
      exact (not_lt_of_ge hw.2) h
    change ENNReal.ofReal (Real.exp (-0*t)) * P {w |
      (t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ Iic 0} = 0
    rw [hz,mul_zero]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
  exact lt_of_not_ge (show ¬ x ≤ 0 from hx)
