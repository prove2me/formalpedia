-- Prove2me | solution 3 for LeastSquares.ratio_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:39.405613+00:00
-- url     : https://prove2.me/submissions/ba49f459-a091-439f-a771-c1ff43167b8d

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
theorem solution {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 ≤ δ / t := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
