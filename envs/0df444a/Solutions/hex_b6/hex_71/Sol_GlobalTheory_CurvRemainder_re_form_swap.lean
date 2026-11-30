-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:41.761916+00:00
-- url     : https://prove2.me/submissions/8bb8bbc5-6881-4e39-bcdf-eafe18385cb9

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {H : Matrix n n ℂ} (hH : H.IsHermitian) (x y : n → ℂ) :
    (form H y x).re = (form H x y).re := by
  rw [← conj_form hH x y, Complex.conj_re]
end GlobalTheory.CurvRemainder
