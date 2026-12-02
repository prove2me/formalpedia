-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.alpha_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:25.07141+00:00
-- url     : https://prove2.me/submissions/971ed89d-b7dc-4d4d-903e-b0ae54d67b66

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution : 0 < h.alpha := by
  linarith [h.one_thirtysecond_lt_alpha]
end SquareMaximality.Rectangle.AnalyticInputs
