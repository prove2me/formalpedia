-- Prove2me | solution 1 for LeastSquares.IsStarShaped.zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:48.219774+00:00
-- url     : https://prove2.me/submissions/d7f81bdb-04f7-446f-ba96-5b1944db5fb1

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
namespace IsStarShaped
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H) :
    (0 : X → ℝ) ∈ H :=
  hH.1
end IsStarShaped
end LeastSquares
