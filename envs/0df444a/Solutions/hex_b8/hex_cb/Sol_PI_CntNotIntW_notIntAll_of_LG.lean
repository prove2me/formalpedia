-- Prove2me | solution 1 for PI.CntNotIntW.notIntAll_of_LG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:50:50.510133+00:00
-- url     : https://prove2.me/submissions/43efc53d-2dbd-4501-9e9d-044f731b13ce

import Mathlib
import Definitions.hex_b8.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Reduce
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
import Theorems.hex_b1.hex_21.Thm_PI_CntNotIntW_intOnEZ_of
import Theorems.hex_64.hex_50.Thm_PI_CntNotIntW_notIntAll_of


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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (hL : IntL) (hG : IntG) : PI.CntLocalParts.NotIntAll :=
  notIntAll_of (intOnEZ_of hL hG)
end PI.CntNotIntW
