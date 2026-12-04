-- Prove2me | solution 1 for blockRatReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:03.67134+00:00
-- url     : https://prove2.me/submissions/451f3d99-63c5-4883-9403-d3bc4917746a

import Mathlib
import Definitions.hex_1d.hex_83.Def_Formalism_PeriodIntegrals_BlockRatReal
import Definitions.hex_d5.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_AntitoneStar
import Definitions.hex_9d.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_NuOfAntitone
import Definitions.hex_0b.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_MapDetGenM
import Definitions.hex_11.hex_92.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BlockRatReal
import Theorems.hex_39.hex_2d.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_Odd_oddStep
import Theorems.hex_16.hex_ba.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_evenStep
import Theorems.hex_ae.hex_5b.Thm_PI_BlockRatReal_stmt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.BlockRatReal.Stmt :=
  PI.BlockRatReal.stmt_of PI.BlockRatReal.UnitaryGroupMassFormula.evenStep PI.BlockRatReal.UnitaryGroupMassFormula.Odd.oddStep
