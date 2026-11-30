-- Prove2me | solution 1 for GlobalTheory.T.eigenvalue_adjoint_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:37.76127+00:00
-- url     : https://prove2.me/submissions/4045b928-448e-47f8-a9c6-b2ee8ff77550

import Mathlib
import Definitions.hex_df.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFacts
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_da.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvalueAdjointFactsStatement
import Theorems.hex_1d.hex_99.Thm_GlobalTheory_CompanionTheory_KerFc_evAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.EvAdj := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.evAdj | exact GlobalTheory.CompanionTheory.KerFc.evAdj | (intros; apply GlobalTheory.CompanionTheory.KerFc.evAdj <;> assumption)
end _root_.GlobalTheory.T
