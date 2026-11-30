-- Prove2me | solution 7 for AvramDividend.Classical.barrier_cstar_global_value_upper_bound_of_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T13:18:45.332206+00:00
-- url     : https://prove2.me/submissions/5153c1d5-762e-4a9a-9c5f-cceb2315d619

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_be.hex_c1.Thm_AvramDividend_Classical_vcstar_unrestricted_upper_bound_of_generator

-- Sweep16 2026-11-05: distinct immutable verification of original generator upper control.
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0))
    (hgen : ∀ y : ℝ, (cstar W).toReal < y →
      X.GeneratorIntegrable (vcstar W) y ∧
        X.generator (vcstar W) y - q * vcstar W y ≤ 0) :
    ∀ x : ℝ, 0 ≤ x →
      valueFunction X q x ≤ ENNReal.ofReal (vcstar W x) := by
  exact vcstar_unrestricted_upper_bound_of_generator
    X hX q hq W hW hc h_smooth hgen
