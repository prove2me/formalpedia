-- Prove2me | solution 2 for GlobalTheory.T.thetaGenerator_place_valuation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:54.165504+00:00
-- url     : https://prove2.me/submissions/801ff5d3-2c16-46f1-b98c-f136da1e1300

import Mathlib
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBoundStatement
import Theorems.hex_8a.hex_9b.Thm_GlobalTheory_ThetaBound_thBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ThBoundSt := by
  first | exact @GlobalTheory.ThetaBound.thBound | exact GlobalTheory.ThetaBound.thBound | (intros; apply GlobalTheory.ThetaBound.thBound <;> assumption)
end _root_.GlobalTheory.T
