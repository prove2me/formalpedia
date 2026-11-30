-- Prove2me | solution 1 for LeastSquares.ratio_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:35.971273+00:00
-- url     : https://prove2.me/submissions/88b42aa0-8c2f-47f4-af42-8aa2e3982750

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_72.hex_63.Thm_LeastSquares_ratio_pos

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 ≤ δ / t :=
  le_of_lt (ratio_pos hδ ht)
end LeastSquares
