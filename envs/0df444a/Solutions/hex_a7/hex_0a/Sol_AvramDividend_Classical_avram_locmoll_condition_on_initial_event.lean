-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_condition_on_initial_event
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:05:39.431697+00:00
-- url     : https://prove2.me/submissions/47893491-08fb-4296-9f97-dc1da0d02e1b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Preserve the entire Lévy structure after conditioning on an initial event. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) (hPA : P A ≠ 0) :
    ∃ Y : SpectrallyNegativeLevy (ProbabilityTheory.cond P A) 𝓕,
      Y.X = X.X ∧ Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.Standing := by
  letI : IsProbabilityMeasure P := X.isProbability
  let Q := ProbabilityTheory.cond P A
  have hAm : MeasurableSet A := 𝓕.rightCont.le 0 A hA
  have hAt (s : ℝ≥0) : MeasurableSet[𝓕.rightCont s] A :=
    𝓕.rightCont.mono (show (0 : ℝ≥0) ≤ s from bot_le) A hA
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hPA
  let I (s t : ℝ≥0) (ω : Ω) := X.X t ω-X.X s ω
  have hMeas (s t : ℝ≥0) : Measurable (I s t) :=
    ((X.adapted t).mono (𝓕.le t) le_rfl).sub ((X.adapted s).mono (𝓕.le s) le_rfl)
  have hQeq (s t : ℝ≥0) (hst : s ≤ t) (B : Set Ω)
      (hB : MeasurableSet[MeasurableSpace.comap (I s t) inferInstance] B) :
      Q B = P B := by
    have he := ((levy_indepIncrements_rightCont X s t hst).indepSet_of_measurableSet
      hB (hAt s)).measure_inter_eq_mul
    change P (B ∩ A) = P B * P A at he
    rw [show Q B = (P A)⁻¹ * P (A ∩ B) from cond_apply hAm P B,
      inter_comm A B,he]
    calc
      _ = P B * ((P A)⁻¹ * P A) := by ac_rfl
      _ = P B := by rw [ENNReal.inv_mul_cancel hPA (measure_ne_top _ _),mul_one]
  have hLaw (s t : ℝ≥0) (hst : s ≤ t) : IdentDistrib (I s t) (I s t) Q P := by
    refine ⟨(hMeas s t).aemeasurable,(hMeas s t).aemeasurable,?_⟩
    ext B hB
    rw [Measure.map_apply (hMeas s t) hB,Measure.map_apply (hMeas s t) hB]
    exact hQeq s t hst _ ⟨B,hB,rfl⟩
  have hXt (t : ℝ≥0) : IdentDistrib (X.X t) (X.X t) Q P := by
    simpa [I,X.X_zero] using hLaw 0 t (show (0 : ℝ≥0) ≤ t from bot_le)
  have hInd (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (I s t) inferInstance) (𝓕 s) Q := by
    apply (indep_iff_forall_indepSet Q).2
    intro B C hB hC
    have hBm : MeasurableSet B := (hMeas s t).comap_le B hB
    have hCm : MeasurableSet C := 𝓕.le s C hC
    apply (indepSet_iff_measure_inter_eq_mul hBm hCm Q).2
    have hCr : MeasurableSet[𝓕.rightCont s] C := 𝓕.le_rightCont s C hC
    have he := ((levy_indepIncrements_rightCont X s t hst).indepSet_of_measurableSet
      hB ((hAt s).inter hCr)).measure_inter_eq_mul
    change P (B ∩ (A ∩ C)) = P B * P (A ∩ C) at he
    rw [hQeq s t hst B hB]
    change ProbabilityTheory.cond P A (B ∩ C) = P B * ProbabilityTheory.cond P A C
    rw [cond_apply hAm P (B ∩ C),cond_apply hAm P C,
      show A ∩ (B ∩ C) = B ∩ (A ∩ C) by ext ω; simp [and_left_comm],
      he]
    ac_rfl
  let Y : SpectrallyNegativeLevy Q 𝓕 :=
    { X := X.X
      c := X.c
      σ := X.σ
      ν := X.ν
      isProbability := inferInstance
      σ_nonneg := X.σ_nonneg
      ν_Ici := X.ν_Ici
      ν_integrable := X.ν_integrable
      X_zero := X.X_zero
      rightCont := X.rightCont
      leftLim := X.leftLim
      noPosJumps := X.noPosJumps
      adapted := X.adapted
      indepIncrements := hInd
      stationaryIncrements := fun s t hst =>
        (hLaw s t hst).trans ((X.stationaryIncrements s t hst).trans (hXt (t-s)).symm)
      laplace := by
        intro t a ha
        have h := (hXt t).comp (show Measurable (fun z : ℝ => Real.exp (a*z)) by fun_prop)
        exact ⟨h.integrable_iff.mpr (X.laplace t a ha).1,
          h.integral_eq.trans (X.laplace t a ha).2⟩ }
  refine ⟨Y,rfl,rfl,rfl,rfl,?_⟩
  change ¬ X.HasMonotonePaths ∧ Integrable (X.X 1) Q ∧ X.Condition33
  exact ⟨hX.1,(hXt 1).integrable_iff.mpr hX.2.1,hX.2.2⟩
