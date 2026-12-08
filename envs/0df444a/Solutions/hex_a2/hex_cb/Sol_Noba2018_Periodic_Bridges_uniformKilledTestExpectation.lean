-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.uniformKilledTestExpectation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:46:48.370799+00:00
-- url     : https://prove2.me/submissions/ba4399a0-466f-4a42-811d-9c85c424da04

import Theorems.hex_ce.hex_b9.Thm_Noba2018_Periodic_Bridges_subprobability_approximate_estimate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (μ : ℝ → ι → Measure Ω) (D : Set ι) (X : Ω → ℝ) (hX : Measurable X)
    (f : ℝ → ℝ) (hf : Measurable f) (s a : ℝ) (E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hMod : ∀ ε > 0, ∃ C > 0, ∀ z ≥ a, |f z-f 0| ≤ ε+C*(Real.exp (s*z)-1)^2)
    (hMass : ∀ᶠ r in atTop, ∀ i ∈ D, μ r i univ ≤ 1)
    (hSupport : ∀ᶠ r in atTop, ∀ i ∈ D, ∀ᵐ w ∂μ r i, a ≤ X w)
    (hMom : ∀ᶠ r in atTop, ∀ i ∈ D,
      Integrable (fun w => (Real.exp (s*X w)-1)^2) (μ r i) ∧
        (∫ w, (Real.exp (s*X w)-1)^2 ∂μ r i) ≤ E r)
    (hDefect : ∀ ε > 0, ∀ᶠ r in atTop, ∀ i ∈ D,
      |f 0| * |(μ r i).real univ-1| < ε) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ i ∈ D, Integrable (f ∘ X) (μ r i) ∧
      |(∫ w, f (X w) ∂μ r i)-f 0| < ε := by
  intro ε hε
  obtain ⟨C,hC,hMod'⟩ := hMod (ε/2) (half_pos hε)
  have he4 : 0 < ε/4 := by linarith
  have H := (hE.const_mul C).eventually (Iio_mem_nhds (show C*0 < ε/4 by simpa using he4))
  filter_upwards [hMass,hSupport,hMom,hDefect (ε/4) he4,H] with r hMr hSr hIr hDr hEr
  intro i hi
  let G (w : Ω) := (Real.exp (s*X w)-1)^2
  have hB : ∀ᵐ w ∂μ r i, |f (X w)-f 0| ≤ ε/2+C*G w :=
    (hSr i hi).mono (fun w hw => hMod' (X w) hw)
  have hQ := Noba2018.Periodic.Bridges.subprobability_approximate_estimate (μ r i)
    (hMr i hi) (f ∘ X) G (f 0) (ε/2) C (hf.comp hX) (hIr i hi).1
    (half_pos hε).le hB
  refine ⟨hQ.1,hQ.2.trans_lt ?_⟩
  have hJ : C*(∫ w, G w ∂μ r i) ≤ C*E r := mul_le_mul_of_nonneg_left (hIr i hi).2 hC.le
  have hJ' : C*(∫ w, G w ∂μ r i) < ε/4 := hJ.trans_lt hEr
  have hD' := hDr i hi
  linarith
