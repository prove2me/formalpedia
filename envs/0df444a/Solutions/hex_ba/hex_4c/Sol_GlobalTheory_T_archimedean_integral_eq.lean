-- Prove2me | solution 1 for GlobalTheory.T.archimedean_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:35.836678+00:00
-- url     : https://prove2.me/submissions/88ef6ffe-5f8f-4b31-a52e-2811c7817506

import Mathlib
import Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegralEq
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_da.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegralEqStatement
import Theorems.hex_e6.hex_ca.Thm_GlobalTheory_CompanionTheory_MixZ_archIntEq_of_integrable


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
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.ArchIntegrableOn → GlobalTheory.CompanionTheory.MixZ.ArchIntEq := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.archIntEq_of_integrable | exact GlobalTheory.CompanionTheory.MixZ.archIntEq_of_integrable | (intros; apply GlobalTheory.CompanionTheory.MixZ.archIntEq_of_integrable <;> assumption)
end _root_.GlobalTheory.T
