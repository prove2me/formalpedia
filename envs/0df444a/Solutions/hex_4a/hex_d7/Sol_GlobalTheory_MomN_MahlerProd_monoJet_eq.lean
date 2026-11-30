-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.monoJet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:35.822251+00:00
-- url     : https://prove2.me/submissions/d6e0076e-e168-4972-8bfe-537e6b3fd1a5

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_MomN_MahlerProd_jet_eq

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
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} [Fintype κ] (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) (m : κ →₀ ℕ) :
    monoJet v f m = ddl v m.toMultiset.toList f 0 :=
  jet_eq v hf _ 0
end GlobalTheory.MomN.MahlerProd
