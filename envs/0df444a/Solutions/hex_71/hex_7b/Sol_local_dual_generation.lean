-- Prove2me | solution 1 for local_dual_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T17:31:47.99325+00:00
-- url     : https://prove2.me/submissions/2bd59928-2ef1-4efc-a1fd-5b72850606f7

import Mathlib
import Definitions.hex_0e.hex_74.Def_Formalism_PeriodIntegrals_LocDualGen
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_LocDualGenOf
import Definitions.hex_7f.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_UnramifiedDualGenerator
import Definitions.hex_0c.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocDualGen
import Theorems.hex_d7.hex_ab.Thm_PI_LocDualGen_FpU_unramified_dual_generator
import Theorems.hex_6c.hex_bb.Thm_PI_LocDualGen_Of_locDualGen_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocDualGen.Stmt :=
  PI.LocDualGen.Of.locDualGen_of PI.LocDualGen.FpU.unramified_dual_generator
