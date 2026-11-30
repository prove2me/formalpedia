-- Prove2me | solution 11 for AvramDividend.Classical.barrier_strategy_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-23T11:52:27.518698+00:00
-- url     : https://prove2.me/submissions/e241d9bd-5243-4db9-8fc6-6ed940027f41

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e1.hex_85.Thm_AvramDividend_Classical_barrier_value_scale_factor
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_a8.hex_d4.Thm_AvramDividend_Classical_barrierSupValue_eq_scale_ratio
import Theorems.hex_40.hex_52.Thm_AvramDividend_Classical_scaleDeriv_pos
import Theorems.hex_5a.hex_aa.Thm_AvramDividend_Classical_ennreal_scale_ratio_cancel

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (W x / deriv W a) := by
  have hfactor :=
    AvramDividend.Classical.barrier_value_scale_factor X hX q hq W hW a ha x hx0 hxa
  have hWa : 0 < W a := hfactor.1
  have hscale : dividendValue X q x (barrierStrategy X x a)
      = ENNReal.ofReal (W x / W a) * dividendValue X q a (barrierStrategy X a a) :=
    hfactor.2
  have hbridge : dividendValue X q a (barrierStrategy X a a) = barrierSupValue X a q :=
    AvramDividend.Classical.barrierValue_self_eq_barrierSupValue X q a
  have hboundary : barrierSupValue X a q = ENNReal.ofReal (W a / deriv W a) :=
    AvramDividend.Classical.barrierSupValue_eq_scale_ratio X hX q hq W hW a ha
  have hderiv : 0 < deriv W a :=
    AvramDividend.Classical.scaleDeriv_pos X hX q hq W hW a ha
  calc dividendValue X q x (barrierStrategy X x a)
        = ENNReal.ofReal (W x / W a) * dividendValue X q a (barrierStrategy X a a) := hscale
    _ = ENNReal.ofReal (W x / W a) * barrierSupValue X a q := by rw [hbridge]
    _ = ENNReal.ofReal (W x / W a) * ENNReal.ofReal (W a / deriv W a) := by rw [hboundary]
    _ = ENNReal.ofReal (W x / deriv W a) := by
      exact AvramDividend.Classical.ennreal_scale_ratio_cancel
        (W x) (W a) (deriv W a) (hW.2.1 x hx0) hWa hderiv
