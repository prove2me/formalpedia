-- Prove2me | solution 1 for PI.StabSplit.fixed_point_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T11:47:13.98791+00:00
-- url     : https://prove2.me/submissions/dec4d4ba-8faf-455f-aaa1-e67b283efc02

import Definitions.hex_d3.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_SubFlag
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_d4.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_FixSub
import Theorems.hex_b7.hex_1e.Thm_PI_StabSplit_FixW_fixed_point_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2 Formalism.QuantumDeterminants.GBasic
noncomputable section
open PI PI.StabSplit
namespace PI.StabSplit
theorem _root_.solution : FixSub := FixW.fixed_point_subgroup
end PI.StabSplit
