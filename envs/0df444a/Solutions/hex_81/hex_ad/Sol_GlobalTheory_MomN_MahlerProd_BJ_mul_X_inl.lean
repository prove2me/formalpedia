-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.BJ_mul_X_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:39.849813+00:00
-- url     : https://prove2.me/submissions/eb2055fd-9ed1-4aac-9e18-7842273ed778

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_02.hex_1f.Thm_GlobalTheory_MomN_MahlerProd_monoJet_add_single
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_MomN_MahlerProd_BJ_monomial
import Theorems.hex_8d.hex_09.Thm_GlobalTheory_MomN_MahlerProd_split_single_inl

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
theorem _root_.solution (v : κ → V) {F : V → ℂ} (G : V → ℂ) (hF : ContDiff ℂ ∞ F) (Q : MvPolynomial (κ ⊕ κ) ℂ) (i : κ) :
    BJ v F G (Q * X (Sum.inl i)) = BJ v (dd (v i) F) G Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c => rw [X, monomial_mul, BJ_monomial, BJ_monomial, mul_one, split_single_inl, monoJet_add_single v hF]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq]
end GlobalTheory.MomN.MahlerProd
