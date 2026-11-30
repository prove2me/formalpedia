-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.uAn_anchor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:44:45.281404+00:00
-- url     : https://prove2.me/submissions/37377223-29ad-4303-8f88-6ca2d628a3e3

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open Formalism.BasicNotions Formalism.MainNotions Finset
variable (D : D7) (L : SizeData₂ D)
namespace GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
theorem _root_.solution (j : ℕ) (τ : D.what₂.Tau) : uAn D j τ (D.R.k - 2) = 0 := sub_self _
end GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
