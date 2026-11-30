-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.oth_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:54:47.867061+00:00
-- url     : https://prove2.me/submissions/438c4e15-b819-4ffd-bef0-6dc6c4df96c3

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_72.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_oth_not_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : PlF D) : oth p ≠ 0 := by
  intro h
  apply oth_not_dvd p
  rw [h]
  exact dvd_zero _
end Formalism.MainNotions.BridgeLemma
