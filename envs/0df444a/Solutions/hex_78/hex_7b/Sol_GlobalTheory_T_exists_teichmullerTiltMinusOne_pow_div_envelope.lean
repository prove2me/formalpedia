-- Prove2me | solution 1 for GlobalTheory.T.exists_teichmullerTiltMinusOne_pow_div_envelope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:54.052245+00:00
-- url     : https://prove2.me/submissions/9d2d89e8-233e-4008-98a6-066a246311fb

import Mathlib
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_44.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelopeStatement
import Theorems.hex_81.hex_92.Thm_GlobalTheory_MemLoc_exists_mu_pow_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ e : Per.Fl l, e.untilt = 1 → ∃ w : Per.Acris0 l, (l : Per.AinfP l) * (w : Per.AinfP l) = algebraMap (Per.Ainf l) (Per.AinfP l) (mu e) ^ (l - 1) ∧ (l : Per.Acris0 l) ∣ w ^ l := by
  first | exact @GlobalTheory.MemLoc.exists_mu_pow_div | exact GlobalTheory.MemLoc.exists_mu_pow_div | (intros; apply GlobalTheory.MemLoc.exists_mu_pow_div <;> assumption)
end _root_.GlobalTheory.T
