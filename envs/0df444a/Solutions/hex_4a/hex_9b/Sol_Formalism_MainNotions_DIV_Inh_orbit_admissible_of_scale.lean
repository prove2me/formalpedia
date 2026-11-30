-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.orbit_admissible_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:04.215915+00:00
-- url     : https://prove2.me/submissions/4188aba5-2007-4029-8798-31ffe38cffd0

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_0c.hex_ad.Thm_Formalism_MainNotions_DIV_Inh_orbit_admissible_of_split_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hx : 3 ≤ L.sc.x ^ (L.sc.ez / 5)) : OrbitParityCond D := by
  have h3 : 3 ≤ ⌊L.sc.x ^ (L.sc.ez / 5)⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  exact orbit_admissible_of_split_bound D (h3.trans L.split_tie)
end Formalism.MainNotions.DIV.Inh
