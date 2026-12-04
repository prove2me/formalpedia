-- Prove2me | solution 1 for PositivityTheory.CW.d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:54.393243+00:00
-- url     : https://prove2.me/submissions/0c5b6642-2f0f-483a-b85b-ec814c99388e

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobBdSeminorm
import Definitions.hex_f9.hex_46.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ExistsNormingFunctional
import Theorems.hex_01.hex_c4.Thm_PositivityTheory_CW_ZeroOnDense_zero_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open PositivityTheory PositivityTheory.CW
namespace PositivityTheory.CW
theorem _root_.solution : D0 := by
  intro n ε H _ _ _ σ hU hI E _ _ _ _ _ _ p π dπ hπ hD T hT h0
  exact ZeroOnDense.zero_on hπ.withSeminorms hD T (fun x y _ _ => map_sub T x y) hT h0
end PositivityTheory.CW
