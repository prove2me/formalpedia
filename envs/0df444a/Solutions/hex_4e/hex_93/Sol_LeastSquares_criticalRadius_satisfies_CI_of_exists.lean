-- Prove2me | solution 1 for LeastSquares.criticalRadius_satisfies_CI_of_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:27.298862+00:00
-- url     : https://prove2.me/submissions/ff27e878-46be-4bbb-b090-eb486c89fefd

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
theorem _root_.solution {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    satisfiesCriticalInequality n σ (criticalRadius n σ H x) H x :=
  h.satisfies_CI
end LeastSquares
