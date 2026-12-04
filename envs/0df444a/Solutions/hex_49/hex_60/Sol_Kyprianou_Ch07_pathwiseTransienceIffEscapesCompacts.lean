-- Prove2me | solution 1 for Kyprianou.Ch07.pathwiseTransienceIffEscapesCompacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:59:34.97671+00:00
-- url     : https://prove2.me/submissions/9cdd2a92-14d6-4e23-bcb7-3c08eb61a5b3

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_37.hex_f9.Thm_Kyprianou_Ch07_lateVisitsProbabilityLeInfiniteOccupationV2
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    IsTransientLevyProcess P X ↔
      ∀ᵐ omega ∂P, Tendsto (fun t : NNReal => |X t omega|) atTop atTop := by
  have occupationTimeFiniteOfEventuallyOutsideV2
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
  have aemeasurableTotalOccupationTimeV2
      {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → Real)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
      (a : Real) : AEMeasurable (occupationTime X a) P := by
    obtain ⟨E, hE, hEa⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let f (z : Ω × ℝ) := E ((fun t => X t z.1), z.2.toNNReal)
    have hf : Measurable f :=
      hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_fst).prodMk
        (measurable_real_toNNReal.comp measurable_snd))
    let g (z : Ω × ℝ) : ENNReal := if |f z| < a then 1 else 0
    have hg : Measurable g := measurable_const.ite (measurableSet_lt hf.abs measurable_const) measurable_const
    let μ : Measure ℝ := volume.restrict (Ici 0)
    refine (Measurable.lintegral_prod_right (f := fun w t => g (w,t)) (ν := μ) hg).aemeasurable.congr ?_
    filter_upwards [hX.2.2.2.2] with w hw
    unfold occupationTime
    apply lintegral_congr
    intro t
    have he : f (w,t) = X t.toNNReal w := hEa (fun u => X u w) (fun u => (hw u).1) t.toNNReal
    simp [g, he]
  have full_measure_ae {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω}
      (hA : NullMeasurableSet A P) (hm : P A = 1) :
      ∀ᵐ w ∂P, w ∈ A := by
    obtain ⟨B, hB, hAB⟩ := hA
    have hn : P B = 1 := (measure_congr hAB).symm.trans hm
    have hb' : MeasurableSet B := hB
    have hnull : P Bᶜ = 0 := by rw [measure_compl hb' (measure_ne_top _ _), hn, measure_univ, tsub_self]
    have hfull : ∀ᵐ w ∂P, w ∈ B := ae_iff.mpr hnull
    filter_upwards [hfull, hAB] with w hw hEq
    exact Eq.mpr hEq hw
  constructor
  · intro h
    have ef (n : Nat) : ∀ᵐ w ∂P, ∃ T : NNReal, ∀ t ≥ T, (n : Real) + 1 ≤ |X t w| := by
      have hm := h ((n : Real) + 2) (by positivity)
      have hz : ∀ᵐ w ∂P, occupationTime X ((n : Real) + 2) w < ⊤ :=
        full_measure_ae P ((aemeasurableTotalOccupationTimeV2 P X hX _).nullMeasurable measurableSet_Iio) hm
      have hnull : P {w | occupationTime X ((n : Real) + 2) w = ⊤} = 0 := by
        have hS : {w : Omega | occupationTime X ((n : Real) + 2) w = ⊤} =
            {w : Omega | ¬occupationTime X ((n : Real) + 2) w < ⊤} := by
          ext w
          simp [lt_top_iff_ne_top]
        rw [hS]
        exact ae_iff.mp hz
      have hb := lateVisitsProbabilityLeInfiniteOccupationV2 P X hX
        ((n : Real) + 1) ((n : Real) + 2) (by positivity) (by linarith)
      rw [hnull, le_zero_iff] at hb
      apply ae_iff.mpr
      have hS : {w : Omega | ¬∃ T : NNReal, ∀ t ≥ T, (n : Real) + 1 ≤ |X t w|} =
          {w : Omega | ∀ T : NNReal, ∃ t ≥ T, |X t w| < (n : Real) + 1} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        push Not
        rfl
      rw [hS]
      exact hb
    have ef' := ae_all_iff.mpr ef
    filter_upwards [ef'] with w hw
    apply tendsto_atTop.mpr
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt a
    obtain ⟨T, hT⟩ := hw n
    exact eventually_atTop.mpr ⟨T, fun t ht => le_trans (by linarith) (hT t ht)⟩
  · intro h a ha
    have hm : ∀ᵐ w ∂P, occupationTime X a w < ⊤ := by
      filter_upwards [h] with w hw
      exact occupationTimeFiniteOfEventuallyOutsideV2 X a w
        (eventually_atTop.mp (tendsto_atTop.mp hw a))
    have he : (Set.univ : Set Omega) =ᵐ[P] {w | occupationTime X a w < ⊤} := by
      filter_upwards [hm] with w hw
      exact propext (iff_of_true (Set.mem_univ w) hw)
    simpa using (measure_congr he).symm

