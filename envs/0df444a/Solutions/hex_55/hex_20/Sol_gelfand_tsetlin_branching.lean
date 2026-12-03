-- Prove2me | solution 1 for gelfand_tsetlin_branching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:11.945078+00:00
-- url     : https://prove2.me/submissions/0426b277-2e2b-4a72-a304-1890e889f420

import Definitions.hex_3d.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_GTBranchOf
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_b7.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTBranch
import Theorems.hex_7d.hex_34.Thm_PI_WGB_extremalFacts_of_A
import Theorems.hex_5b.hex_36.Thm_PI_WGB_fixed_line_exists
import Theorems.hex_03.hex_05.Thm_PI_WGB_gTBranch_of_steps
import Theorems.hex_43.hex_1b.Thm_PI_WGB_highest_weight_vector_exists
import Theorems.hex_c0.hex_f3.Thm_PI_WGB_realize_of
import Theorems.hex_6c.hex_48.Thm_PI_WGB_stable_complement_exists
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.GTBranch :=
  PI.WGB.gTBranch_of_steps highest_weight_irreducible (PI.WGB.extremalFacts_of_A highest_weight_irreducible) PI.WGB.fixed_line_exists
    PI.WGB.stable_complement_exists PI.WGB.highest_weight_vector_exists
    (PI.WGB.realize_of highest_weight_irreducible (PI.WGB.extremalFacts_of_A highest_weight_irreducible) PI.WGB.fixed_line_exists
      PI.WGB.stable_complement_exists PI.WGB.highest_weight_vector_exists)
