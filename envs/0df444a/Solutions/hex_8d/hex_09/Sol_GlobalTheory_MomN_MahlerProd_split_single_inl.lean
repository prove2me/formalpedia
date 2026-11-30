-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.split_single_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:04:47.996801+00:00
-- url     : https://prove2.me/submissions/e1e5813e-344b-4184-9855-6502ed967516

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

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
theorem _root_.solution (e : κ ⊕ κ →₀ ℕ) (i : κ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp (e + Finsupp.single (Sum.inl i) 1) =
      ((Finsupp.sumFinsuppAddEquivProdFinsupp e).1 + Finsupp.single i 1, (Finsupp.sumFinsuppAddEquivProdFinsupp e).2) := by
  classical
  ext j <;> simp [Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.snd_sumFinsuppAddEquivProdFinsupp,
    Finsupp.single_apply]
end GlobalTheory.MomN.MahlerProd
