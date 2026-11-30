-- Prove2me | solution 1 for GlobalTheory.T.unipotent_hecke_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:15:05.024736+00:00
-- url     : https://prove2.me/submissions/31f7af0c-53d3-4ad4-b1bc-d73c04d661eb

import Mathlib
import Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_81.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupportStatement
import Theorems.hex_6f.hex_35.Thm_GlobalTheory_CompanionTheory_QuotU_h2U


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
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.QuotientIntegralCompactOpen := by
  first | exact @GlobalTheory.CompanionTheory.QuotU.h2U | exact GlobalTheory.CompanionTheory.QuotU.h2U | (intros; apply GlobalTheory.CompanionTheory.QuotU.h2U <;> assumption)
end _root_.GlobalTheory.T
