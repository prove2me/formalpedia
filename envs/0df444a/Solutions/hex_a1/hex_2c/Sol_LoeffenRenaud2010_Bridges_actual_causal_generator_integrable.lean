-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_causal_generator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:49:54.087003+00:00
-- url     : https://prove2.me/submissions/79b3d878-6c67-4522-b067-0a9e7ecbec7e

import Theorems.hex_05.hex_b5.Thm_LoeffenRenaud2010_Bridges_actual_lipschitz_generator_integrable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (f : ℝ → ℝ)
    (hM : Monotone f) (h0 : ∀ t, 0 ≤ f t)
    (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative f) :
    ∀ x > 0, X.GeneratorIntegrable f x := by
  intro x hx
  refine LoeffenRenaud2010.Bridges.actual_lipschitz_generator_integrable X hm f hM.measurable hC hLip
    x hx (f x) 0 (h0 x) le_rfl (fun u hu => ?_)
  rw [abs_of_nonneg (h0 u),zero_mul,add_zero]
  exact hM hu
