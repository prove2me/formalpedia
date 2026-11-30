-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave4_02_esscher_reflected_finset_projective_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T13:14:19.531126+00:00
-- url     : https://prove2.me/submissions/d4307f98-1bbc-4c2f-a346-5f59e7d39e7f

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_4c.hex_1a.Thm_AvramDividend_Classical_esscher_bounded_stop_stoppedHistory_observable_terminal_consistency
import Theorems.hex_80.hex_a2.Thm_AvramDividend_Classical_barrierStrategy_adapted
import Theorems.hex_6f.hex_85.Thm_AvramDividend_Classical_barrierStrategy_self_eq_runningSup
import Theorems.hex_63.hex_c3.Thm_AvramDividend_Classical_reflectedSup_adapted

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- The entire finite-dimensional law of the actual record regulator and
reflected drawdown is independent of the later Esscher terminal horizon. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q)
    (I : Finset ℝ≥0)
    (H T₁ T₂ : ℝ≥0)
    (hIH : ∀ t ∈ I, t ≤ H)
    (hT₁ : H + 1 ≤ T₁) (hT₂ : H + 1 ≤ T₂) :
    Measure.map
      (fun ω : Ω => fun i : I =>
        (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (φ * X.X T₁ ω - (T₁ : ℝ) * X.ψ φ)))) =
    Measure.map
      (fun ω : Ω => fun i : I =>
        (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (φ * X.X T₂ ω - (T₂ : ℝ) * X.ψ φ)))) := by
  have hfun : barrierStrategy X 0 0 = fun t ω => runningSup X t ω := by
    funext t ω
    exact barrierStrategy_self_eq_runningSup X 0 ω t
  have hadapt : Adapted 𝓕 (fun t ω => runningSup X t ω) := by
    simpa only [hfun] using barrierStrategy_adapted X 0
  let Y : Ω → I → ℝ × ℝ := fun ω i =>
    (runningSup X (i : ℝ≥0) ω, reflectedSup X (i : ℝ≥0) ω)
  have hYfil : Measurable[𝓕 H] Y := by
    refine (@measurable_pi_iff Ω I (fun _ : I => ℝ × ℝ) (𝓕 H) (fun _ => inferInstance) Y).2 ?_
    intro i
    have hit : (i : ℝ≥0) ≤ H := hIH (i : ℝ≥0) i.property
    have hs : Measurable[𝓕 H] (fun ω => runningSup X (i : ℝ≥0) ω) :=
      (hadapt (i : ℝ≥0)).mono (𝓕.mono hit) le_rfl
    have hr : Measurable[𝓕 H] (fun ω => reflectedSup X (i : ℝ≥0) ω) :=
      (reflectedSup_adapted X (i : ℝ≥0)).mono (𝓕.mono hit) le_rfl
    exact hs.prodMk hr
  have hY : Measurable Y := hYfil.mono (𝓕.le H) le_rfl
  have hstop : IsStoppingTime 𝓕
      (fun _ : Ω => (H : WithTop ℝ≥0)) := by
    intro s
    by_cases hs : H ≤ s
    · simp [hs]
    · simp [hs]
  have hYstop : ∀ A : Set (I → ℝ × ℝ), MeasurableSet A →
      ∀ s : ℝ≥0, MeasurableSet[𝓕 s]
        ((Y ⁻¹' A) ∩ {ω : Ω | H ≤ s}) := by
    intro A hA s
    by_cases hs : H ≤ s
    · have hm : Measurable[𝓕 s] Y :=
        hYfil.mono (𝓕.mono hs) le_rfl
      simpa [hs] using hm hA
    · simp [hs]
  exact esscher_bounded_stop_stoppedHistory_observable_terminal_consistency
    X φ (le_of_lt hφ) (fun _ : Ω => H) hstop
    H (fun _ => le_rfl) T₁ T₂ hT₁ hT₂ Y hY hYstop
