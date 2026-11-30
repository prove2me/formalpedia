-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.B.one_le_xpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:56.16567+00:00
-- url     : https://prove2.me/submissions/5ef357eb-4f9f-4fa4-8d6d-d8c1d55d9083

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B
namespace Formalism.MainNotions.AuxBlock8.Pf.St.B
theorem _root_.solution (s : Scale) (y : ℝ) (hy : 0 ≤ y) : 1 ≤ s.x ^ y := Real.one_le_rpow s.one_lt_alt.le hy
end Formalism.MainNotions.AuxBlock8.Pf.St.B
