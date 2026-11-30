-- Prove2me | solution 1 for lintegralTransversalSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:29.284365+00:00
-- url     : https://prove2.me/submissions/e088ec1d-e854-48db-a4f6-58bb5764ab80

import Mathlib
import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_FoldUnfold
import Definitions.hex_fa.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingIdentity_FoldUnfoldMain
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Theorems.hex_5d.hex_12.Thm_PI_FoldUnfold_UnitaryGroupMassFormula_foldUnfold_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FoldUnfold.FoldUnfold :=
  PI.FoldUnfold.UnitaryGroupMassFormula.foldUnfold_main
