-- Prove2me | solution 5 for AvramDividend.Classical.scaleDeriv_continuous_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-26T13:19:24.616767+00:00
-- url     : https://prove2.me/submissions/37e12e17-5f73-474c-9660-b4b7ac24dddc

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_92.hex_e7.Thm_AvramDividend_Classical_scaleDeriv_continuous
import Theorems.hex_4f.hex_3d.Thm_AvramDividend_Classical_scaleDeriv_tendsto_atTop

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ContinuousOn (deriv W) (Ioi 0) ∧
      Filter.Tendsto (deriv W) Filter.atTop Filter.atTop := by
  exact ⟨AvramDividend.Classical.scaleDeriv_continuous X hX q hq W hW,
    AvramDividend.Classical.scaleDeriv_tendsto_atTop X hX q hq W hW⟩
