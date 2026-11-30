-- Prove2me | solution 1 for Formalism.FG.FormalGroupLawMap.map_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T16:33:00.803328+00:00
-- url     : https://prove2.me/submissions/b7d935f8-c973-41ba-82e5-d6b4c1b9264a

import Definitions.hex_32.hex_31.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftFE
import Definitions.hex_92.hex_9a.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FrobSqV
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_8a.hex_aa.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_GroupV
import Definitions.hex_90.hex_e0.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftAsm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FG Formalism.FG.FormalGroupLawMap
open MvPowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]
namespace Formalism.FG.FormalGroupLawMap
theorem _root_.solution {σ : Type*} (h : R →+* S) (hh : Function.Injective h) {f g : MvPowerSeries σ R}
    (e : map h f = map h g) : f = g := by
  ext n
  have := congrArg (coeff n) e
  simp only [coeff_map] at this
  exact hh this
end Formalism.FG.FormalGroupLawMap
