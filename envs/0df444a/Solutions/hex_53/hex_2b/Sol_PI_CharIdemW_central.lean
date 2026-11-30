-- Prove2me | solution 1 for PI.CharIdemW.central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T09:38:52.484851+00:00
-- url     : https://prove2.me/submissions/15adbbd6-44a5-40ff-b572-7f3d7dc8bfe4

import Mathlib
import Definitions.hex_95.hex_93.Def_Formalism_PeriodIntegrals_CharIdem
import Definitions.hex_53.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Development
import Definitions.hex_31.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Central
import Theorems.hex_c5.hex_b8.Thm_PI_CharIdemW_idempotent_mul_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open PI PI.CharIdemW
open PI.CharIdem
variable {G : Type} [Group G] [Fintype G]
namespace PI.CharIdemW
theorem _root_.solution : Central := by
  intro G _ _ V x
  exact idempotent_mul_comm V x
end PI.CharIdemW
