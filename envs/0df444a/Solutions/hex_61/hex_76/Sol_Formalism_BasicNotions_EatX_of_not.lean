-- Prove2me | solution 1 for Formalism.BasicNotions.EatX_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:35:54.442833+00:00
-- url     : https://prove2.me/submissions/26951847-0722-4d4b-b62c-5309522be60f

import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
namespace Formalism.BasicNotions
theorem _root_.solution {D : D7} (L : SizeData₂ D) (c : ErrC) (j : ℕ) {p : ℕ} (h : ¬ IsCs D p) : EatX L c j p = 0 := if_neg h
end Formalism.BasicNotions
