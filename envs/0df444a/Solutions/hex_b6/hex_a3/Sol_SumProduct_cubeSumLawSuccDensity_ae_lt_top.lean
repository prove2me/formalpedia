-- Prove2me | solution 1 for SumProduct.cubeSumLawSuccDensity_ae_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:03:51.200464+00:00
-- url     : https://prove2.me/submissions/9814674f-ff54-4d94-a27f-f8ad005afd8d

import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
import Definitions.hex_26.hex_12.Def_SumProduct_SincIntegral
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_69.hex_f3.Def_SumProduct_CubeSectionCore
import Theorems.hex_0f.hex_5a.Thm_SumProduct_measurable_cubeSumLawSuccDensity
import Theorems.hex_e2.hex_ab.Thm_SumProduct_cubeSumLawSuccDensity_lintegral_ne_top

set_option autoImplicit true
open MeasureTheory
open scoped ENNReal MeasureTheory FourierTransform
open SumProduct
noncomputable section
namespace SumProduct
theorem _root_.solution (n : ℕ) :
    ∀ᵐ x : ℝ ∂volume, cubeSumLawSuccDensity n x < ∞ := by
  exact ae_lt_top (measurable_cubeSumLawSuccDensity n)
    (cubeSumLawSuccDensity_lintegral_ne_top n)
end SumProduct
