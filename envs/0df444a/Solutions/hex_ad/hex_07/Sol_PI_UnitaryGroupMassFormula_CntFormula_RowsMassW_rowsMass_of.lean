-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowsMass_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:49.263034+00:00
-- url     : https://prove2.me/submissions/090fc1eb-096d-4984-86c2-08a546bd345f

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
import Definitions.hex_ac.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOf
import Theorems.hex_9c.hex_5a.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_lamGlue
import Theorems.hex_b7.hex_0c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowsMass_of_lamGlue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.Pf.Cnt
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hH : HostDict) (hG : RowsGenus) : RowsMass :=
  rowsMass_of_lamGlue hH hG lamGlue
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
