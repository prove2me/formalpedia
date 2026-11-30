-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.LJ_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:29.307558+00:00
-- url     : https://prove2.me/submissions/b44186aa-3e64-4df6-8eb5-315d9dbbbb99

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_02.hex_1f.Thm_GlobalTheory_MomN_MahlerProd_monoJet_add_single
import Theorems.hex_60.hex_28.Thm_GlobalTheory_MomN_MahlerProd_LJ_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {κ : Type} [Fintype κ]
open MvPolynomial
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) (p : MvPolynomial κ ℂ) (i : κ) :
    LJ v f (p * X i) = LJ v (dd (v i) f) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [X, monomial_mul, LJ_monomial, LJ_monomial, mul_one, monoJet_add_single v hf]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq]
end GlobalTheory.MomN.MahlerProd
