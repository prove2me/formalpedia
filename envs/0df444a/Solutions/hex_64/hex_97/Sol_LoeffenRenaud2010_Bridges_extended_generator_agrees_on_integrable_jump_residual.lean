-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:20:57.243749+00:00
-- url     : https://prove2.me/submissions/62990085-6efc-4627-ab81-151c2758192c

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (x : ℝ)
    (hf : X.GeneratorIntegrable f x) :
    LoeffenRenaud2010.generatorPositiveFinite X f x ∧
    LoeffenRenaud2010.generator X f x = (X.generator f x : EReal) := by
  have hf' : IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand f x) (Iio 0) X.ν := hf
  have hi := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf'
  have hp := hf'.lintegral_lt_top
  have hn : (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal
      (-SpectrallyNegativeLevy.generatorIntegrand f x y) ∂X.ν) < ⊤ := by
    simpa only [Pi.neg_apply] using hf'.neg.lintegral_lt_top
  refine ⟨hp, ?_⟩
  simp only [LoeffenRenaud2010.generator, SpectrallyNegativeLevy.generator, hi]
  rw [← EReal.coe_ennreal_toReal hp.ne, ← EReal.coe_ennreal_toReal hn.ne,
    ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring
