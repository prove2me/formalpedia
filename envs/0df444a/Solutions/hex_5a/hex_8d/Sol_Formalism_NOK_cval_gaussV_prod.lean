-- Prove2me | solution 1 for Formalism.NOK.cval_gaussV_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:28:21.394433+00:00
-- url     : https://prove2.me/submissions/7694e00c-a66a-46ae-ae39-a55fec627115

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Theorems.hex_98.hex_e4.Thm_Formalism_NOK_cval_gaussV_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.NOK
theorem _root_.solution (hM : GaussMul) (hU : GaussUnit) {x : ℝ} (hx : 0 < x)
    (f : ℕ → PowerSeries O) (n : ℕ) :
    gaussV x (∏ s ∈ Finset.range n, f s) = ∑ s ∈ Finset.range n, gaussV x (f s) := by
  induction n with
  | zero => rw [Finset.prod_range_zero, Finset.sum_range_zero, cval_gaussV_one hU hx.le]
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, hM O x hx, ih]
end Formalism.NOK
