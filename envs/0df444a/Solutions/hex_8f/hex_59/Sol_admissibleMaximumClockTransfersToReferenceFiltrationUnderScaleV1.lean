-- Prove2me | solution 1 for admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:23:35.416398+00:00
-- url     : https://prove2.me/submissions/e9d2dd68-e17e-4356-96b8-fffa2a6cd6b9

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L L₀ : NNReal → Ω → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL₀ : IsAdmissibleLocalTimeAtMaximum P G X L₀)
    (hGComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (G t) A)
    (c : NNReal) (hScale : ∀ᵐ w ∂P, ∀ (t : NNReal), L t w = c*L₀ t w) :
    IsAdmissibleLocalTimeAtMaximum P G X L := by
  obtain ⟨_,_,_,hShape,hNonzero,_,hRegC,hMark⟩ := hL
  obtain ⟨hG,hGrc,hLm,_,_,hReg₀,_,_⟩ := hL₀
  have hMeas (t : NNReal) : @Measurable Ω NNReal (G t) inferInstance (L t) := by
    intro B hB
    let N : Set Ω := {w | L t w ≠ c*L₀ t w}
    have hn : P N = 0 := ae_iff.mp (hScale.mono fun w hw => hw t)
    have hmN := hGComplete t N hn
    have hmB : @MeasurableSet Ω (G t) ((fun w => c*L₀ t w) ⁻¹' B) :=
      (measurable_const.mul (hLm t)) hB
    have hBad : P ((L t ⁻¹' B) ∩ N) = 0 := measure_mono_null inter_subset_right hn
    have hBadm := hGComplete t _ hBad
    have he : L t ⁻¹' B = (((fun w => c*L₀ t w) ⁻¹' B) \ N) ∪ ((L t ⁻¹' B) ∩ N) := by
      ext w
      by_cases hw : w ∈ N
      · simp [hw]
      · have hh : L t w = c*L₀ t w := not_not.mp hw
        simp [hw,hh]
    rw [he]
    exact (hmB.diff hmN).union hBadm
  refine ⟨hG,hGrc,hMeas,hShape,hNonzero,?_,hRegC,hMark⟩
  intro T hT hContact A hA B hB
  let C (p : NNReal → ℝ × ℝ × NNReal) (t : NNReal) := ((p t).1,(p t).2.1,c*(p t).2.2)
  have hC : Measurable C := by
    apply measurable_pi_lambda
    intro t
    exact ((measurable_pi_apply t).fst).prodMk
      (((measurable_pi_apply t).snd.fst).prodMk
        (measurable_const.mul (measurable_pi_apply t).snd.snd))
  have hR := hReg₀ T hT hContact A hA (C ⁻¹' B) (hC hB)
  have hShift : ∀ᵐ w ∂P, T w ≠ ⊤ →
      ShiftedLocalTimeTriple X L T w = C (ShiftedLocalTimeTriple X L₀ T w) := by
    filter_upwards [hScale] with w hw
    intro ht
    funext r
    dsimp [ShiftedLocalTimeTriple,C]
    rw [if_neg ht,if_neg ht]
    simp [hw,mul_tsub]
  have hOrig : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w = C (OriginalLocalTimeTriple X L₀ w) := by
    filter_upwards [hScale] with w hw
    funext r
    dsimp [OriginalLocalTimeTriple,C]
    simp [hw,mul_tsub]
  have hE : {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} =ᵐ[P]
      {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L₀ T w ∈ C ⁻¹' B} := by
    filter_upwards [hShift] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B) ↔
      (T w ≠ ⊤ ∧ w ∈ A ∧ C (ShiftedLocalTimeTriple X L₀ T w) ∈ B)
    by_cases ht : T w = ⊤
    · simp [ht]
    · simp [hw ht]
  have hE₀ : {w | OriginalLocalTimeTriple X L w ∈ B} =ᵐ[P]
      {w | OriginalLocalTimeTriple X L₀ w ∈ C ⁻¹' B} := by
    filter_upwards [hOrig] with w hw
    apply propext
    change OriginalLocalTimeTriple X L w ∈ B ↔ C (OriginalLocalTimeTriple X L₀ w) ∈ B
    rw [hw]
  rw [measure_congr hE,measure_congr hE₀]
  exact hR
