-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.LJ_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:15.531934+00:00
-- url     : https://prove2.me/submissions/280cb0ae-1f06-489d-b1f3-4b91334e6f67

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_6e.hex_db.Thm_GlobalTheory_MomN_MahlerProd_lin_monomial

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
theorem _root_.solution (v : κ → V) (f : V → ℂ) (m : κ →₀ ℕ) (c : ℂ) :
    LJ v f (monomial m c) = c * monoJet v f m := by
  exact lin_monomial _ _ _
end GlobalTheory.MomN.MahlerProd
