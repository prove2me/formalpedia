-- Prove2me | solution 1 for GlobalTheory.T.sum_lambda_pull_rho_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:54:27.744437+00:00
-- url     : https://prove2.me/submissions/f81e76b5-7104-4ba7-a5a7-6a1c93b0e174

import Mathlib
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
import Theorems.hex_90.hex_7b.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_sum_lam_pull_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n g : ℕ} (a : Fin n → ℂ) (w : Ext (1 + 1 + g)), ∑ S : Finset (Fin (1 + 1)), lamL S (pullFullL a (rhoL (n := n) S w)) = w := by
  first | exact @GlobalTheory.TorsionForm.OneVec.Reassemble.sum_lam_pull_rho | exact GlobalTheory.TorsionForm.OneVec.Reassemble.sum_lam_pull_rho | (intros; apply GlobalTheory.TorsionForm.OneVec.Reassemble.sum_lam_pull_rho <;> assumption)
end _root_.GlobalTheory.T
