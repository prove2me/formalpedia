-- Prove2me | solution 1 for LeastSquares.abs_smul_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:00.071159+00:00
-- url     : https://prove2.me/submissions/4784125d-307c-43e1-9615-8d2ad54abffc

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {α x : ℝ} (hα : 0 ≤ α) :
    |α * x| = α * |x| := by
  rw [abs_mul, abs_of_nonneg hα]
end LeastSquares
