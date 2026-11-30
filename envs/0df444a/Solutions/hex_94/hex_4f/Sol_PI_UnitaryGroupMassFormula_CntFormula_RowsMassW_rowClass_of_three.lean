-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowClass_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:06:06.594264+00:00
-- url     : https://prove2.me/submissions/f2b08aff-b88c-4679-934d-68566114d218

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Theorems.hex_44.hex_ed.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowSplitF_of
import Theorems.hex_8f.hex_b3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowClass_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (h1 : RowDualFrame) (h2 : RowZUnit) (h3 : TraceOne) : RowClass :=
  rowClass_of_split (rowSplitF_of h1 h2 h3)
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
