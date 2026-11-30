-- Prove2me | solution 1 for Formalism.NG.globalModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T12:43:41.879921+00:00
-- url     : https://prove2.me/submissions/280ec120-6096-4274-8100-a3d76ed9ddce

import Definitions.hex_3f.hex_39.Def_Formalism_CharacterColumnKernels_StatGlobalModule
import Definitions.hex_93.hex_4e.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalConcreteOf
import Definitions.hex_85.hex_7a.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GenFin
import Definitions.hex_a2.hex_d8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CupKillAdm
import Definitions.hex_4a.hex_99.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalModuleOf
import Theorems.hex_41.hex_ae.Thm_Formalism_NG_globalModule_of
import Theorems.hex_45.hex_e4.Thm_Formalism_NG_finPres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.NG
universe u v w x
namespace Formalism.NG
theorem _root_.solution : StatGlobalModule := globalModule_of finPres
end Formalism.NG
