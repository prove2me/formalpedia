-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.LR.hT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:34.208797+00:00
-- url     : https://prove2.me/submissions/77b391d2-a48e-4c19-a94f-d92ecd5488f8

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.LR
theorem _root_.solution {x y : S.V} : S.hT x y = 0 ↔ S.hT y x = 0 := S.herm.eq_iff
end PI.UnitaryGroupMassFormula.BetaLUniq.LR
