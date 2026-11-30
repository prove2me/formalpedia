-- Prove2me | solution 1 for PI.CntNotIntW.frIntG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:41.383721+00:00
-- url     : https://prove2.me/submissions/b84c8b2c-ef86-4c24-ad7f-cccfb1acb3ee

import Mathlib
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Theorems.hex_d7.hex_6d.Thm_PI_CntNotIntW_deltaInvG_of
import Theorems.hex_8a.hex_76.Thm_PI_CntNotIntW_frIntG_of_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (hL : LocDiff) (hD : DiffG) : FrIntG := frIntG_of_delta (deltaInvG_of hL hD)
end PI.CntNotIntW
