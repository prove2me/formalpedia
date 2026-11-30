-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:07:02.460266+00:00
-- url     : https://prove2.me/submissions/9efeea57-57b3-49b8-b257-0e877bd89e2d

import Mathlib
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ProdAbsNormDifferentIdealPowers
import Definitions.hex_9a.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NMPseudoOf
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
import Definitions.hex_dd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DeterminantLocal
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Theorems.hex_b5.hex_8c.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_JD
import Theorems.hex_e2.hex_58.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_determinant_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (hE : JordanExists) : Formalism.L2.SG.Pf.Cnt.NormMM :=
  normMM_of_JD hE determinant_local
end PI.UnitaryGroupMassFormula.CntFormula.R6
