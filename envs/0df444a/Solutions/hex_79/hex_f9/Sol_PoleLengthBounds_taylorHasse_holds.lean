-- Prove2me | solution 1 for PoleLengthBounds.taylorHasse_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:55:35.605006+00:00
-- url     : https://prove2.me/submissions/318d474b-2985-4cb3-b97a-50223ce1e4e5

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_e5.hex_81.Thm_PoleLengthBounds_taylorHasse_of
import Theorems.hex_0f.hex_ce.Thm_PI_PoleLengthCount_ymDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution : TaylorHasse := taylorHasse_of PI.PoleLengthCount.ymDeriv
end PoleLengthBounds
