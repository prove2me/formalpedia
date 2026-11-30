-- Prove2me | solution 1 for transference_successive_minima
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T11:57:57.066043+00:00
-- url     : https://prove2.me/submissions/9950b72b-cad5-4cba-99b2-0a413141049b

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_da.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Skeleton
import Definitions.hex_93.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Poisson
import Definitions.hex_68.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_NumericMain
import Definitions.hex_ea.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_KeySmall
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Theorems.hex_20.hex_17.Thm_P2M_PI_Tr_transferenceMinima_of__e4ff42dc2360
import Theorems.hex_ce.hex_51.Thm_PI_Tr_gaussStep
import Theorems.hex_45.hex_1c.Thm_PI_Tr_keySmall
import Theorems.hex_4b.hex_18.Thm_PI_Tr_poissonGauss


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.TransferenceMinima :=
  PI.Tr.transferenceMinima_of' PI.Tr.poissonGauss PI.Tr.gaussStep PI.Tr.keySmall
