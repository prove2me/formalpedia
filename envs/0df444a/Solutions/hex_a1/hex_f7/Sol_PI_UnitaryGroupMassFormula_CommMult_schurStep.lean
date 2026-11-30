-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CommMult.schurStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T10:39:05.013447+00:00
-- url     : https://prove2.me/submissions/a7fd420b-5c06-47d3-b442-865e0ce96eb7

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_93.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_SchurStep
import Definitions.hex_17.hex_e3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchurIrreducible
import Definitions.hex_4b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_SchurStepAlt
import Theorems.hex_61.hex_f0.Thm_UpperTheory_Reformulated_B_SchurIrreducible_schurStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CommMult
open Matrix
namespace PI.UnitaryGroupMassFormula.CommMult
theorem _root_.solution : SchurStep :=
  _root_.UpperTheory.Reformulated.B.SchurIrreducible.schurStep
end PI.UnitaryGroupMassFormula.CommMult
