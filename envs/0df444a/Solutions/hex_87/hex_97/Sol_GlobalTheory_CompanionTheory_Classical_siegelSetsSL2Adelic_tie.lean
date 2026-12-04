-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Classical.siegelSetsSL2Adelic_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:06:04.088957+00:00
-- url     : https://prove2.me/submissions/8b375028-cac0-47a4-8047-0576274e382c

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Theorems.hex_84.hex_a0.Thm_GroundTheory_BlockD_siegelSetsSL2Adelic_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Classical
namespace GlobalTheory.CompanionTheory.Classical
theorem _root_.solution : Formalism.D.siegelSetsSL2Adelic :=
  GroundTheory.BlockD.siegelSetsSL2Adelic_holds
end GlobalTheory.CompanionTheory.Classical
