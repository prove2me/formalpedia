-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.quotRightInv_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:26.096158+00:00
-- url     : https://prove2.me/submissions/9eaa1a48-fcb4-4d06-968c-c54576765667

import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_b7.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotInv
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Theorems.hex_02.hex_0e.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_quotRightInv__0774ba4c8c97
import Theorems.hex_aa.hex_fa.Thm_quotient_invariant
import Theorems.hex_9e.hex_ff.Thm_quotient_measure_unitary_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution : Formalism.MainNotions.LowestKTypeMultiplicity.QuotRightInv := quotRightInv' quotient_invariant quotient_measure_unitary_group
end Formalism.MainNotions.S.Pv.Mom
