-- Prove2me | solution 1 for PositivityTheory.CW.c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:35.96638+00:00
-- url     : https://prove2.me/submissions/e2188556-bac2-4f73-ad01-3d91f0c49afc

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_30.hex_1d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
import Theorems.hex_03.hex_c5.Thm_PositivityTheory_CW_DerivativeContinuity_hasDerivAt_Dw
import Theorems.hex_81.hex_af.Thm_GlobalTheory_TypeSum_Std_hasDerivAt_Dw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
namespace PositivityTheory.CW
theorem _root_.solution : C6 := fun _ _ _ _ _ _ _ hU hI _ hl _ hw _ hX => DerivativeContinuity.hasDerivAt_Dw hU hI hl hw hX
end PositivityTheory.CW
