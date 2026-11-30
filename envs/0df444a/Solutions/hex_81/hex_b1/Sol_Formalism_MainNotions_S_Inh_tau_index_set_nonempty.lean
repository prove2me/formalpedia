-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.tau_index_set_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:28.078174+00:00
-- url     : https://prove2.me/submissions/55fc0aac-1eef-49cb-bd9d-f91eb0c438c6

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) : Nonempty D.what₂.Tau := by
  first
  | exact D.eTau.nonempty
  | exact ⟨D.eTau.symm 1⟩
end Formalism.MainNotions.S.Inh
