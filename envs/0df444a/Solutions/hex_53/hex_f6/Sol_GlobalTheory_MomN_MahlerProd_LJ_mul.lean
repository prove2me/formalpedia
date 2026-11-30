-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.LJ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:50.385552+00:00
-- url     : https://prove2.me/submissions/48b46242-e43c-4690-8bd9-449df5b70b19

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_87.hex_0c.Thm_GlobalTheory_MomN_MahlerProd_contDiff_dd
import Theorems.hex_89.hex_d8.Thm_GlobalTheory_MomN_MahlerProd_dd_mul
import Theorems.hex_91.hex_e4.Thm_GlobalTheory_MomN_MahlerProd_monoJet_zero
import Theorems.hex_60.hex_28.Thm_GlobalTheory_MomN_MahlerProd_LJ_monomial
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_MomN_MahlerProd_BJ_monomial
import Theorems.hex_b9.hex_3b.Thm_GlobalTheory_MomN_MahlerProd_LJ_mul_X
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_MomN_MahlerProd_LJ_fun_add
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_MomN_MahlerProd_BJ_mul_X_inl
import Theorems.hex_15.hex_00.Thm_GlobalTheory_MomN_MahlerProd_BJ_mul_X_inr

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
theorem _root_.solution (v : κ → V) (P : MvPolynomial κ ℂ) : ∀ (F G : V → ℂ), ContDiff ℂ ∞ F → ContDiff ℂ ∞ G →
    LJ v (fun z => F z * G z) P = BJ v F G (cop P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro F G hF hG
    have h0 : Finsupp.sumFinsuppAddEquivProdFinsupp (0 : κ ⊕ κ →₀ ℕ) = (0, 0) := map_zero _
    rw [cop, aeval_C, algebraMap_eq, C_apply, C_apply, LJ_monomial, BJ_monomial, h0, monoJet_zero v (hF.mul hG),
      monoJet_zero v hF, monoJet_zero v hG]
  | add p q hp hq =>
    intro F G hF hG
    rw [map_add, map_add, map_add, hp F G hF hG, hq F G hF hG]
  | mul_X p i ih =>
    intro F G hF hG
    rw [LJ_mul_X v (hF.mul hG), dd_mul _ hF hG, LJ_fun_add v ((contDiff_dd _ hF).mul hG) (hF.mul (contDiff_dd _ hG)),
      ih _ _ (contDiff_dd _ hF) hG, ih _ _ hF (contDiff_dd _ hG), map_mul, cop, aeval_X, ← cop, mul_add, map_add,
      BJ_mul_X_inl v G hF, BJ_mul_X_inr v F hG]
end GlobalTheory.MomN.MahlerProd
