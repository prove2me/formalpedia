-- Prove2me | solution 1 for Formalism.L2.SG.MassRatio.cm_discriminant_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T12:04:44.668873+00:00
-- url     : https://prove2.me/submissions/d4e31a6c-9962-4c2e-8e5c-895ffa03aedf

import Mathlib
import Definitions.hex_a4.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_MassRatio
import Definitions.hex_76.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMDiscriminantSquare_Development
import Definitions.hex_8f.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMDiscriminantSquare_SubMemDifferentIdeal
import Definitions.hex_ca.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMDiscriminantSquare_FinrankTwoOf
import Definitions.hex_d9.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDiscSq
import Theorems.hex_26.hex_31.Thm_PIW_CMDiscSq_discSq_of
import Theorems.hex_6e.hex_e0.Thm_PIW_CMDiscSq_relDegTwo
import Theorems.hex_5d.hex_5c.Thm_PIW_CMDiscSq_relDiffTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.L2.SG.MassRatio
theorem _root_.solution : Formalism.L2.SG.MassRatio.DiscSq :=
  PIW.CMDiscSq.discSq_of PIW.CMDiscSq.relDiffTop PIW.CMDiscSq.relDegTwo
end Formalism.L2.SG.MassRatio
