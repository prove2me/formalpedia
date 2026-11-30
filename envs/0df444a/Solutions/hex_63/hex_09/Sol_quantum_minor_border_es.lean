-- Prove2me | solution 1 for quantum_minor_border_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:03:36.653053+00:00
-- url     : https://prove2.me/submissions/5880503d-58ef-4ec5-8bdd-5a9cb329defe

import Definitions.hex_39.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderSignIdentity_SkipOneEqSuccAbove
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_57.hex_bb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmBorderES
import Theorems.hex_6c.hex_9e.Thm_PI_UnitaryGroupMassFormula_QmBorderES_qmBorderES_of
import Theorems.hex_9d.hex_a8.Thm_quantum_minor_column_expansion
import Theorems.hex_c2.hex_57.Thm_quantum_minor_row_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.QmBorderES := PI.UnitaryGroupMassFormula.QmBorderES.qmBorderES_of quantum_minor_column_expansion quantum_minor_row_expansion
