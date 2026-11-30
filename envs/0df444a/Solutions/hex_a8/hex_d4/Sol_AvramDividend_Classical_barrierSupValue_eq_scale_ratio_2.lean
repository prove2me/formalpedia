-- Prove2me | solution 2 for AvramDividend.Classical.barrierSupValue_eq_scale_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T06:51:37.237536+00:00
-- url     : https://prove2.me/submissions/e4e9bc1c-87b8-448d-8a87-a396b4a36513

import Theorems.hex_6b.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one
import Theorems.hex_40.hex_52.Thm_AvramDividend_Classical_scaleDeriv_pos
import Theorems.hex_3c.hex_69.Thm_AvramDividend_Classical_barrierSupValue_of_stopped_renewal_bounds
import Theorems.hex_6b.hex_82.Thm_AvramDividend_Classical_barrierSupValue_stopped_renewal_lower_bound
import Theorems.hex_c6.hex_c3.Thm_AvramDividend_Classical_barrierSupValue_stopped_renewal_upper_bound

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Recover the scale derivative formula from the recorded renewal bounds. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    barrierSupValue X a q = ENNReal.ofReal (W a / deriv W a) := by
  have hC1 := scaleFunction_contDiff_one X hX q hq W hW
  have hD : HasDerivAt W (deriv W a) a :=
    ((hC1.contDiffAt (isOpen_Ioi.mem_nhds ha)).differentiableAt (by norm_num)).hasDerivAt
  have hp : 0 < deriv W a := scaleDeriv_pos X hX q hq W hW a ha
  exact barrierSupValue_of_stopped_renewal_bounds X hX q hq W hW a ha
    hD (ne_of_gt hp)
    (barrierSupValue_stopped_renewal_lower_bound X hX q hq W hW a ha hD (ne_of_gt hp))
    (barrierSupValue_stopped_renewal_upper_bound X hX q hq W hW a ha hD (ne_of_gt hp))
