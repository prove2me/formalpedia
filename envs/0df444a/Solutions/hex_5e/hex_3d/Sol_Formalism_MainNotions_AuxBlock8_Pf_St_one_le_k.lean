-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.one_le_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:26:22.71004+00:00
-- url     : https://prove2.me/submissions/a8e9df26-ec82-4ed0-8cdc-72b64f851082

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
theorem _root_.solution (D : D7) : (1 : ℝ) ≤ (D.R.k : ℝ) := by
  have h := D.R.m_add_three_le_k
  exact_mod_cast (by omega : 1 ≤ D.R.k)
end Formalism.MainNotions.AuxBlock8.Pf.St
