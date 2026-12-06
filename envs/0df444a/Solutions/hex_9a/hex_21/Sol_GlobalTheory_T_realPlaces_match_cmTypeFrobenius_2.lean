-- Prove2me | solution 2 for GlobalTheory.T.realPlaces_match_cmTypeFrobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:08:45.689653+00:00
-- url     : https://prove2.me/submissions/3c0de7a8-8c02-4aff-b305-7619446da5e4

import Mathlib
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlacesMatchCmTypeFrobeniusOfParameters
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_13.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlacesMatchCmTypeFrobeniusOfParametersStatement
import Theorems.hex_cd.hex_5f.Thm_GlobalTheory_GoodDepth_placeTie_of_pins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (T : Core D), T.Q.Pins → PlaceTie (numOf D L) T.Q.c (fun z => DV.tauEmb D (plOf D z)) := by
  first | exact @GlobalTheory.GoodDepth.placeTie_of_pins | exact GlobalTheory.GoodDepth.placeTie_of_pins | (intros; apply GlobalTheory.GoodDepth.placeTie_of_pins <;> assumption)
end _root_.GlobalTheory.T
