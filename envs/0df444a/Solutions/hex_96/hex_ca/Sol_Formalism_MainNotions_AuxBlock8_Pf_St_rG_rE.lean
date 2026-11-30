-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.rG_rE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:28.911341+00:00
-- url     : https://prove2.me/submissions/6e2e02af-2825-4560-bfe1-a63ede8100fc

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (s : Scale) : rG s = rE s.eps := rfl
end Formalism.MainNotions.AuxBlock8.Pf.St
