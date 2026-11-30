-- Prove2me | solution 1 for ssAscent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:52:53.007611+00:00
-- url     : https://prove2.me/submissions/45499666-3740-4164-a82c-99098c1f95c3

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_56.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_RangeMapRep
import Definitions.hex_a6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_SemisimpleOfTraceFormNondegenerate
import Definitions.hex_2a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilpotentAscent
import Definitions.hex_b9.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceFormNondegenerateBaseChange
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Theorems.hex_19.hex_57.Thm_PI_SSAscent_UnitaryGroupMassFormula_downStep_of
import Theorems.hex_f5.hex_22.Thm_PI_SSAscent_UnitaryGroupMassFormula_semisimpleOfTraceFormNondegenerate
import Theorems.hex_fd.hex_1c.Thm_PI_SSAscent_UnitaryGroupMassFormula_ssAscent_of
import Theorems.hex_ee.hex_ca.Thm_PI_SSAscent_UnitaryGroupMassFormula_traceFormNondegenerate_baseChange
import Theorems.hex_cf.hex_6b.Thm_PI_SSAscent_UnitaryGroupMassFormula_trace_nilpotent_ascent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SSAscent :=
  PI.SSAscent.UnitaryGroupMassFormula.ssAscent_of
    (PI.SSAscent.UnitaryGroupMassFormula.downStep_of PI.SSAscent.UnitaryGroupMassFormula.trace_nilpotent_ascent)
    PI.SSAscent.UnitaryGroupMassFormula.traceFormNondegenerate_baseChange
    PI.SSAscent.UnitaryGroupMassFormula.semisimpleOfTraceFormNondegenerate
