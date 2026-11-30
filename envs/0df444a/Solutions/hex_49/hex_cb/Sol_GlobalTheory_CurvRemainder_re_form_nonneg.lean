-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:19.535207+00:00
-- url     : https://prove2.me/submissions/48997f73-0a81-41e8-94a2-49bf666884c7

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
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
theorem _root_.solution {H : Matrix n n ℂ} (hH : H.PosSemidef) (x : n → ℂ) :
    0 ≤ (form H x x).re := by
  rw [← gnorm_sq hH]; positivity
end GlobalTheory.CurvRemainder
