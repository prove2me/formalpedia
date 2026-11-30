-- Prove2me | solution 18 for AvramDividend.Classical.cstar_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-26T13:15:45.986574+00:00
-- url     : https://prove2.me/submissions/efab5e10-292e-4438-9307-ed8a91f8ea7f

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Theorems.hex_77.hex_ab.Thm_AvramDividend_Classical_cstar_lt_top_of_bv_standing
import Theorems.hex_7f.hex_2c.Thm_AvramDividend_Classical_cstar_lt_top_of_corrected_exit_and_C1
import Theorems.hex_3e.hex_4f.Thm_AvramDividend_Classical_two_sided_exit_before_ruin_identity_corrected
import Theorems.hex_31.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_standing

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    cstar W < ⊤ := by
  by_cases hbv : X.BoundedVariation
  · exact AvramDividend.Classical.cstar_lt_top_of_bv_standing
      X hX q hq W hW hbv
  · exact AvramDividend.Classical.cstar_lt_top_of_corrected_exit_and_C1
      X hX q hq W hW
      (fun a x ha hx0 hxa =>
        AvramDividend.Classical.two_sided_exit_before_ruin_identity_corrected
          X hX q hq W hW a x ha hx0 hxa)
      (AvramDividend.Classical.scaleFunction_contDiff_one_of_standing
        X hX q hq W hW)
