-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:45.472206+00:00
-- url     : https://prove2.me/submissions/a45e481c-83c9-4fe2-bff8-7fd904777bb3

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_55.hex_26.Thm_Renaud2019_Parisian_Bridges_generatorContinuousOnOfEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (N : ℝ) (hN : 0 ≤ N) (hB : ∀ y, ‖F y‖ ≤ N)
    (hg : Continuous g) (hF : ∀ y, HasDerivAt F (g y) y)
    (hFit : ¬ L.BoundedVariation → ContDiff ℝ 1 g) :
    Continuous (L.generator F) ∧ (∀ y, L.GeneratorIntegrable F y) ∧
      ∀ a b, ∃ w : ℝ → ℝ, Measurable w ∧ IntegrableOn w (Iio (0:ℝ)) L.ν ∧
        ∀ y ∈ Icc a b, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand F y z‖ ≤ w z := by
  have he : deriv F = g := funext (fun z => (hF z).deriv)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun z => (hF z).continuousAt)
  have hEnv (a b : ℝ) : ∃ w : ℝ → ℝ, Measurable w ∧ IntegrableOn w (Iio (0:ℝ)) L.ν ∧
      ∀ y ∈ Icc a b, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand F y z‖ ≤ w z := by
    refine Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand L F a b 1 N
      zero_lt_one le_rfl hN (fun y _ => (hF y).differentiableAt) (he.symm ▸ hg.continuousOn)
      ?_ ?_ (fun y _ => hB y)
    · intro h y _
      rw [he]
      exact (hFit h).differentiable (by norm_num) y
    · intro h
      rw [he]
      exact (hFit h).continuous_deriv_one.continuousOn
  have hσ : Continuous (fun y => L.σ^2/2*iteratedDeriv 2 F y) := by
    by_cases h : L.σ = 0
    · simpa only [h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul] using
        (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
    · have h' : ¬ L.BoundedVariation := fun H => h H.1
      simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero,he]
      exact continuous_const.mul (hFit h').continuous_deriv_one
  have hm (y : ℝ) : Measurable (SpectrallyNegativeLevy.generatorIntegrand F y) :=
    (((hc.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo)))
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_ ,hEnv⟩
  · intro y
    obtain ⟨w,_,hi,hW⟩ := hEnv (y-1) (y+1)
    have H := Renaud2019.Parisian.Bridges.generatorContinuousOnOfEnvelope L F (Icc (y-1) (y+1))
      hc (he.symm ▸ hg.continuousOn) hσ.continuousOn w hi hW
    exact (H y ⟨by linarith,by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · intro y
    obtain ⟨w,_,hi,H⟩ := hEnv y y
    apply hi.mono' (hm y).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
    exact H y ⟨le_rfl,le_rfl⟩ z hz
