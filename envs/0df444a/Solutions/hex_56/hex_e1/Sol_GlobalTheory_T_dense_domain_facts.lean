-- Prove2me | solution 1 for GlobalTheory.T.dense_domain_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:10.818411+00:00
-- url     : https://prove2.me/submissions/06cbc31b-765a-4eea-8e89-dc506de9b9d7

import Mathlib
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDomainFacts
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_94.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDomainFactsStatement
import Theorems.hex_0c.hex_86.Thm_GlobalTheory_CompanionTheory_DenseCpt_denseD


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.DenseD := by
  first | exact @GlobalTheory.CompanionTheory.DenseCpt.denseD | exact GlobalTheory.CompanionTheory.DenseCpt.denseD | (intros; apply GlobalTheory.CompanionTheory.DenseCpt.denseD <;> assumption)
end _root_.GlobalTheory.T
