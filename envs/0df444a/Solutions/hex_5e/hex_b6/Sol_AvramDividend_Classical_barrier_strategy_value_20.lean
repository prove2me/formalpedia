-- Prove2me | solution 20 for AvramDividend.Classical.barrier_strategy_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-29T23:19:05.176151+00:00
-- url     : https://prove2.me/submissions/002e342e-a51e-41bd-8594-a2b4572e9cc5

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_87.hex_0d.Thm_AvramDividend_Classical_barrierStrategy_value_eq_exit_factor
import Theorems.hex_a8.hex_d4.Thm_AvramDividend_Classical_barrierSupValue_eq_scale_ratio
import Theorems.hex_59.hex_53.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_standing
import Theorems.hex_40.hex_52.Thm_AvramDividend_Classical_scaleDeriv_pos
import Theorems.hex_5a.hex_aa.Thm_AvramDividend_Classical_ennreal_scale_ratio_cancel

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Genuine stopped dividend valuation below a positive reflecting barrier. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    dividendValue X q x (barrierStrategy X x a) =
      ENNReal.ofReal (W x / deriv W a) := by
  have hWa : 0 < W a :=
    scaleFunction_strict_pos_of_standing X hX q hq W hW a ha
  have hWx : 0 ≤ W x := hW.2.1 x hx0
  have hd : 0 < deriv W a := scaleDeriv_pos X hX q hq W hW a ha
  calc
    dividendValue X q x (barrierStrategy X x a) =
        ENNReal.ofReal (W x / W a) * barrierSupValue X a q :=
      barrierStrategy_value_eq_exit_factor X hX q hq W hW a ha x hx0 hxa
    _ = ENNReal.ofReal (W x / W a) *
          ENNReal.ofReal (W a / deriv W a) := by
      rw [barrierSupValue_eq_scale_ratio X hX q hq W hW a ha]
    _ = ENNReal.ofReal (W x / deriv W a) :=
      ennreal_scale_ratio_cancel (W x) (W a) (deriv W a) hWx hWa hd
