-- Prove2me | solution 1 for Formalism.MainNotions.J.idxRowTie_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:38.943768+00:00
-- url     : https://prove2.me/submissions/09da77f4-bdcc-4dea-aaae-9521b11127ee

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Theorems.hex_ed.hex_df.Thm_Formalism_MainNotions_J_splitsF_g
import Theorems.hex_08.hex_90.Thm_Formalism_MainNotions_J_idxRowTie_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) : IdxRowTie D := idxRowTie_of D (splitsF_g D)
end Formalism.MainNotions.J
