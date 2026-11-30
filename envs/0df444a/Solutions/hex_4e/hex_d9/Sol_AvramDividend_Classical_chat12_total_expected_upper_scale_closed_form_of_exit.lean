-- Prove2me | solution 1 for AvramDividend.Classical.chat12_total_expected_upper_scale_closed_form_of_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-26T18:48:23.169402+00:00
-- url     : https://prove2.me/submissions/7933494a-26e8-4671-aa9a-4a694994c34f

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_f2.hex_19.Thm_AvramDividend_Classical_chat12_total_expected_upper_geometric_closed_form
import Mathlib.Analysis.Complex.Exponential

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε)
    (hWright : 0 < W (a + ε)) (hWa : 0 ≤ W a)
    (hWinc : W a < W (a + ε))
    (hExit : (∫⁻ ω, if
          (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
          ENNReal.ofReal (Real.exp
            (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) = ENNReal.ofReal (W a / W (a + ε))) :
    (∑' n : ℕ, (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal (ε * Real.exp
          (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
      else 0 ∂P)) ≤
      ENNReal.ofReal ε *
        (1 - ENNReal.ofReal (W a / W (a + ε)))⁻¹ := by
  have hRatio : 0 ≤ W a / W (a + ε) :=
    div_nonneg hWa (le_of_lt hWright)
  exact chat12_total_expected_upper_geometric_closed_form
    X hX q hq a ε ha hε (W a / W (a + ε)) hRatio hExit
