-- Prove2me | solution 1 for LeastSquares.empiricalProcess_error_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:39.542958+00:00
-- url     : https://prove2.me/submissions/e92079f5-8813-4dfd-84a1-4f80c798a4f3

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {n : ℕ} {X : Type*} (M : RegressionModel n X)
    (f_hat : X → ℝ) (w : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, w i * (f_hat (M.x i) - M.f_star (M.x i)) =
    empiricalProcess n M.x (fun y => f_hat y - M.f_star y) w := by
  rfl
end LeastSquares
