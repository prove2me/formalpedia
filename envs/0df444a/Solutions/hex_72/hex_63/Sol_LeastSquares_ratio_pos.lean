-- Prove2me | solution 1 for LeastSquares.ratio_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:48.868445+00:00
-- url     : https://prove2.me/submissions/7fda187a-0538-4fa5-84d7-c1e468fbfb65

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 < δ / t :=
  div_pos hδ ht
end LeastSquares
