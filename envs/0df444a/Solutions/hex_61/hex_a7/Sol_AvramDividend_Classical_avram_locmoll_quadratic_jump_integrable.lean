-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_quadratic_jump_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:35:18.142694+00:00
-- url     : https://prove2.me/submissions/5d5f58c6-a303-44fb-96ef-376a7d6794a2

import Mathlib
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_ce.hex_ee.Thm_AvramDividend_Classical_generatorIntegrand_exp_mul
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun y : ℝ => Real.exp (ρ*y)*(Real.exp y-1)^2) (Iio 0) X.ν := by
  let g : ℝ → ℝ → ℝ := fun r y => Real.exp (r*y) - 1 -
    r*y*(Ioo (-1 : ℝ) 1).indicator 1 y
  have hw : IntegrableOn (fun y : ℝ => min 1 (y^2)) (Iio (0 : ℝ)) X.ν :=
    (levyWeight_integrable X).integrableOn
  have hint (r : ℝ) (hr : 0 ≤ r) : IntegrableOn (g r) (Iio (0 : ℝ)) X.ν := by
    have h := levy_exponential_generatorIntegrable_of_moment X r 0 hr hw
    change IntegrableOn (fun y : ℝ => SpectrallyNegativeLevy.generatorIntegrand
      (fun z : ℝ => Real.exp (r*z)) 0 y) (Iio (0 : ℝ)) X.ν at h
    simpa only [g,generatorIntegrand_exp_mul,mul_zero,Real.exp_zero,one_mul] using h
  have h0 := hint ρ hρ
  have h1 := hint (ρ+1) (by linarith)
  have h2 := hint (ρ+2) (by linarith)
  have hp (y : ℝ) : g (ρ+2) y - 2*g (ρ+1) y + g ρ y =
      Real.exp (ρ*y) * (Real.exp (y)-1)^2 := by
    dsimp [g]
    rw [show (ρ+2)*y = ρ*y + (y+y) by ring,Real.exp_add,Real.exp_add,
      show (ρ+1)*y = ρ*y+y by ring,Real.exp_add]
    ring
  exact ((h2.sub (h1.const_mul 2)).add h0).congr (Filter.Eventually.of_forall hp)
