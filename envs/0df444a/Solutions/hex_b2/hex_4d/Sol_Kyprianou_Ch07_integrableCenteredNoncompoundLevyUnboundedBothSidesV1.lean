-- Prove2me | solution 1 for Kyprianou.Ch07.integrableCenteredNoncompoundLevyUnboundedBothSidesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:12:58.027477+00:00
-- url     : https://prove2.me/submissions/22b56ae9-6ad4-4ca9-bb71-b81d527e173c

import Mathlib
import Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Every centred integrable noncompound Lévy process has unbounded
supremum and negative infimum almost surely. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0) :
    P {w | BddAbove (range (fun t : NNReal => X t w))} = 0 ∧
    P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0 := by
  have hFin := (hasFiniteIntegral_iff_norm (X 1)).mp hInt.2
  have hp : positiveMeanPart P X < ⊤ := by
    apply lt_of_le_of_lt _ hFin
    exact lintegral_mono (fun w => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact le_abs_self _))
  have hn : negativeMeanPart P X < ⊤ := by
    apply lt_of_le_of_lt _ hFin
    exact lintegral_mono (fun w => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs _))
  have hEq : positiveMeanPart P X = negativeMeanPart P X := by
    have h := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt
    rw [hMean] at h
    change 0 = (positiveMeanPart P X).toReal - (negativeMeanPart P X).toReal at h
    have he : (positiveMeanPart P X).toReal = (negativeMeanPart P X).toReal := by linarith
    rw [← ENNReal.ofReal_toReal hp.ne,← ENNReal.ofReal_toReal hn.ne,he]
  have hNon : IsNontrivialLevyProcess P X := by
    have h := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNC 0
    have hV : (volume.restrict (Ioi (0:ℝ))) ≠ 0 := by
      intro hz
      have hh := congrArg (fun M : Measure ℝ => M univ) hz
      simp [Real.volume_Ioi] at hh
    let : (ae (volume.restrict (Ioi (0:ℝ)))).NeBot := ae_neBot.mpr hV
    obtain ⟨r,hr⟩ := h.exists
    refine ⟨r.toNNReal,?_⟩
    have hm : MeasurableSet {w | X r.toNNReal w = 0} :=
      measurableSet_eq_fun (hX.1 _) measurable_const
    have hc := measure_compl (μ:=P) hm (measure_ne_top P _)
    rw [hr] at hc
    have he : {w | X r.toNNReal w ≠ 0} = {w | X r.toNNReal w = 0}ᶜ := rfl
    rw [he,hc]
    simp
  have hOsc := Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates P X hX hEq hp hNon
  constructor
  · apply (show P {w | ¬ ¬ BddAbove (range (fun t : NNReal => X t w))} = 0 → _ from by simp)
    apply ae_iff.mp
    filter_upwards [hOsc] with w hw
    intro hb
    obtain ⟨M,hM⟩ := hb
    obtain ⟨t,_,ht⟩ := hw.1 (M+1) 0
    have hh := hM (show X t w ∈ range (fun t => X t w) from ⟨t,rfl⟩)
    linarith
  · apply (show P {w | ¬ ¬ BddAbove (range (fun t : NNReal => -X t w))} = 0 → _ from by simp)
    apply ae_iff.mp
    filter_upwards [hOsc] with w hw
    intro hb
    obtain ⟨M,hM⟩ := hb
    obtain ⟨t,_,ht⟩ := hw.2 (M+1) 0
    have hh := hM (show -X t w ∈ range (fun t => -X t w) from ⟨t,rfl⟩)
    linarith
