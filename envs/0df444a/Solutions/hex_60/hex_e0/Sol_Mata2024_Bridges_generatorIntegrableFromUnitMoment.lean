-- Prove2me | solution 1 for Mata2024.Bridges.generatorIntegrableFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:00:47.817426+00:00
-- url     : https://prove2.me/submissions/ff9ffb72-da14-4f7a-b89d-3966d7626230

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_9d.hex_04.Thm_Noba2021_Bridges_generatorIntegrabilityOfLargeMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hM : Integrable (M.X 1) P) (f d e : ℝ → ℝ) (h : Noba2021.Cline1 f d)
    (h2 : ¬ Noba2021.BV M → Noba2021.Cline2 f d e) :
    ∀ x > 0, Integrable (Noba2021.jumpIntegrand f d x) M.ν := by
  have hm := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M hM
  exact Noba2021.Bridges.generatorIntegrabilityOfLargeMoment M f d e h h2
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hm⟩
