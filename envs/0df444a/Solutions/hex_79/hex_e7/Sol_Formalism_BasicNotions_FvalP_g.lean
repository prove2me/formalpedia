-- Prove2me | solution 1 for Formalism.BasicNotions.FvalP_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:14:16.897228+00:00
-- url     : https://prove2.me/submissions/e353f11f-f61f-4e9b-a322-c2e99a055bc7

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced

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
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}
namespace Formalism.BasicNotions
theorem _root_.solution (hg : p ∈ L.gTypes) : FvalP L j p = FTypeG D j := if_pos hg
end Formalism.BasicNotions
