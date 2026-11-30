-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:53.53255+00:00
-- url     : https://prove2.me/submissions/75770018-7b28-4b79-ad16-c791c1dee1cc

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_CurvRemainder_re_form_nonneg
import Theorems.hex_c6.hex_ea.Thm_GlobalTheory_HermFrame_gnorm_parallelogram
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq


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
theorem _root_.solution {H : Matrix n n ℂ} (hH : H.PosSemidef) (x y : n → ℂ) :
    (form H (x - y) (x - y)).re ≤ 2 * ((form H x x).re + (form H y y).re) := by
  have h := gnorm_parallelogram hH x y
  rw [gnorm_sq hH, gnorm_sq hH, gnorm_sq hH, gnorm_sq hH] at h
  linarith [re_form_nonneg hH (x + y)]
end GlobalTheory.CurvRemainder
