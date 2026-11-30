-- Prove2me | solution 1 for AvramDividend.Classical.barrierStrategy_value_eq_exit_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T19:02:22.846602+00:00
-- url     : https://prove2.me/submissions/7c131623-daa8-40e8-aa68-3d7fa633f28f

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_2f.hex_4d.Thm_AvramDividend_Classical_barrierStrategy_value_eq_killed_exit_integral_mul_boundaryValue
import Theorems.hex_3e.hex_1c.Thm_AvramDividend_Classical_two_sided_exit_before_ruin_integral_identity
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    dividendValue X q x (barrierStrategy X x a) =
      ENNReal.ofReal (W x / W a) * barrierSupValue X a q := by
  have hmarkov :=
    AvramDividend.Classical.barrierStrategy_value_eq_killed_exit_integral_mul_boundaryValue
      X hX q hq a x ha hx0 hxa
  have hexit :=
    AvramDividend.Classical.two_sided_exit_before_ruin_integral_identity
      X hX q hq W hW a x ha hx0 hxa
  rw [hmarkov, hexit,
    AvramDividend.Classical.barrierValue_self_eq_barrierSupValue X q a]
