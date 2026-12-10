-- Prove2me | solution 1 for Mata2024.Bridges.averageRetainsStoppedPoissonLocally
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:16:02.996712+00:00
-- url     : https://prove2.me/submissions/491a1da2-ef7f-4964-ab74-52c909ad92c9

import Theorems.hex_06.hex_9f.Thm_Mata2024_Bridges_averageWeightedShiftFubini
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsFiniteMeasure Q]
    (w f : ℝ→ℝ) (L L' : ℝ≥0) (hw : LipschitzWith L w) (hf : LipschitzWith L' f)
    (Z b : Ω→ℝ) (hmZ : Measurable Z) (hiZ : Integrable Z P) (hmb : Measurable b)
    (hb0 : ∀ ω, 0≤b ω) (hb1 : ∀ ω, b ω≤1)
    (Y c : Ω'→ℝ) (hmY : Measurable Y) (hiY : Integrable Y Q) (hmc : Measurable c)
    (hc0 : ∀ ω, 0≤c ω) (hc1 : ∀ ω, c ω≤1)
    (l u ε r : ℝ) (hε : 0 < ε)
    (h : ∀ y∈Icc l u, w y=(∫ ω,b ω*w (y+Z ω) ∂P)+r*(∫ ω,c ω*f (y+Y ω) ∂Q)) :
    let A (g : ℝ→ℝ) (x : ℝ) := (∫ s in ε..2*ε,g (x+s))/ε
    ∀ x∈Icc l (u-2*ε), A w x=(∫ ω,b ω*A w (x+Z ω) ∂P)+r*(∫ ω,c ω*A f (x+Y ω) ∂Q) := by
  dsimp only
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict (Ioc ε (2*ε)) : Measure ℝ)
  obtain ⟨hP,hμ,hInt,hAvg⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hP
  have hh : Integrable (fun s : ℝ => s) μ := hInt _ (continuous_id.intervalIntegrable _ _)
  intro x hx
  have H : ∀ᵐ s ∂μ,
      w (x+s)=(∫ ω,b ω*w (x+s+Z ω) ∂P)+r*(∫ ω,c ω*f (x+s+Y ω) ∂Q) := by
    filter_upwards [hμ] with s hs
    exact h _ ⟨by linarith [hx.1,hs.1],by linarith [hx.2,hs.2]⟩
  have J1 := Mata2024.Bridges.averageWeightedShiftFubini P μ hh w L hw Z b hmZ hiZ hmb hb0 hb1 x
  have J2 := Mata2024.Bridges.averageWeightedShiftFubini Q μ hh f L' hf Y c hmY hiY hmc hc0 hc1 x
  have R := integral_congr_ae H
  rw [integral_add J1.1 (J2.1.const_mul r),integral_const_mul,J1.2,J2.2] at R
  have hA (g : ℝ→ℝ) (y : ℝ) : (∫ s,g (y+s) ∂μ)=(∫ s in ε..2*ε,g (y+s))/ε := hAvg _
  simp_rw [hA] at R
  exact R
