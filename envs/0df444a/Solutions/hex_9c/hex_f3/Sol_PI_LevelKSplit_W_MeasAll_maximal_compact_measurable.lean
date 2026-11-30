-- Prove2me | solution 1 for PI.LevelKSplit.W.MeasAll.maximal_compact_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T10:25:07.391881+00:00
-- url     : https://prove2.me/submissions/f8dadf51-30dd-481f-b1f8-80165fbf17f2

import Mathlib
import Definitions.hex_ea.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_MeasurableSetBorelOfIsClosed
import Definitions.hex_cf.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ContinuousAtPlace
import Definitions.hex_d8.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevelSAllOfExistSMeasKf
import Definitions.hex_07.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_MeasAll
import Theorems.hex_1a.hex_6f.Thm_PI_LevelKSplit_W_Cont_continuous_at_place
import Theorems.hex_21.hex_0f.Thm_PI_LevelKSplit_W_Meas_lattice_borel
import Theorems.hex_c0.hex_79.Thm_PI_LevelKSplit_W_Meas_measKf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.MeasAll
namespace PI.LevelKSplit.W.MeasAll
theorem _root_.solution : PI.LevelKSplit.W.MeasKfAll :=
  PI.LevelKSplit.W.Meas.measKf_of PI.LevelKSplit.W.Cont.continuous_at_place
    PI.LevelKSplit.W.Meas.lattice_borel
end PI.LevelKSplit.W.MeasAll
