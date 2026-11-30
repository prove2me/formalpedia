-- Prove2me | solution 1 for qnYLeibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:17.587631+00:00
-- url     : https://prove2.me/submissions/2501dda4-40cf-4380-a6da-301ddbb20f10

import Definitions.hex_2b.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_YOperatorLeibnizRule
import Definitions.hex_03.hex_7a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnYLeibniz
import Theorems.hex_a8.hex_e4.Thm_QnYLeibnizW_y_operator_leibniz_rule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.YLeibniz := QnYLeibnizW.y_operator_leibniz_rule
