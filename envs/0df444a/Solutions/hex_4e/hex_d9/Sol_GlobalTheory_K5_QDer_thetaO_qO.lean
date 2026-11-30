-- Prove2me | solution 1 for GlobalTheory.K5.QDer.thetaO_qO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:04.169215+00:00
-- url     : https://prove2.me/submissions/ae6e5ed6-d3e0-474d-8a12-cd25b4c91cfc

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_88.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZp
import Theorems.hex_2c.hex_ee.Thm_GlobalTheory_K5_QDer_thetaFun_qL
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_BK_complDer_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QDer
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.QDer
theorem _root_.solution : thetaO p (qO p) = qO p := by
  rw [thetaO, qO, GlobalTheory.BK.complDer_algebraMap]
  exact congrArg _ (thetaFun_qL p)
end GlobalTheory.K5.QDer
