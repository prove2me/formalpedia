-- Prove2me | solution 1 for ProbabilityTheory.HasLaw.ae_eq_const_of_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:09:32.987998+00:00
-- url     : https://prove2.me/submissions/f7edd1a4-89e3-4967-9375-f59bd6a62654

import Mathlib

open MeasureTheory ENNReal WithLp

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}



variable {𝓧} {m𝓧 : MeasurableSpace 𝓧} {X : Ω → 𝓧} {μ : Measure 𝓧} {P : Measure Ω}



-- don't upstream this: it's too specific. Delete it here eventually.

set_option autoImplicit false

theorem solution {X : Ω → ℝ} {μ : ℝ} (hX : HasLaw X (gaussianReal μ 0) P) :
    ∀ᵐ ω ∂P, X ω = μ := by
  have hmap : Measure.map X P = Measure.dirac μ := by
    rw [← ProbabilityTheory.gaussianReal_zero_var]
    exact hX.map_eq
  rw [ae_iff]
  have hset : {ω : Ω | ¬ X ω = μ} = X ⁻¹' ({μ}ᶜ) := by
    ext ω; simp
  rw [hset]
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (MeasurableSet.singleton μ).compl]
  rw [hmap]
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton μ).compl]
  simp

