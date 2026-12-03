-- Prove2me | solution 1 for highest_weight_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:20:49.785307+00:00
-- url     : https://prove2.me/submissions/a01cd2a8-326e-466e-b393-15c1ec8fde65

import Definitions.hex_f7.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_Assembly
import Definitions.hex_f0.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ConstructionA
import Definitions.hex_4f.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ConstructionB
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Theorems.hex_77.hex_b2.Thm_PI_WHw_closure_eq_nabla
import Theorems.hex_27.hex_62.Thm_PI_WHw_fixed_vectors_killed
import Theorems.hex_d3.hex_2e.Thm_PI_WHw_highest_weight_in_closure
import Theorems.hex_d3.hex_58.Thm_PI_WHw_hwIrred_of
import Theorems.hex_0b.hex_d8.Thm_PI_WHw_stable_subspace_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.HwIrred :=
  PI.WHw.hwIrred_of PI.WHw.stable_subspace_closed PI.WHw.fixed_vectors_killed PI.WHw.highest_weight_in_closure
    PI.WHw.closure_eq_nabla
