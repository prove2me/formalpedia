-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_JD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:57:58.176135+00:00
-- url     : https://prove2.me/submissions/1e8ad9fb-76d8-416d-9d8c-ccf8776a54b7

import Mathlib
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ProdAbsNormDifferentIdealPowers
import Definitions.hex_9a.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NMPseudoOf
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
import Definitions.hex_dd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DeterminantLocal
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Theorems.hex_a6.hex_6f.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_extension
import Theorems.hex_a3.hex_13.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_nMPseudo_of
import Theorems.hex_fd.hex_26.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_NM
import Theorems.hex_40.hex_72.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_norm_mass_assembly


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
theorem _root_.solution (hE : JordanExists) (hD : DetLocal) : Formalism.L2.SG.Pf.Cnt.NormMM :=
  normMM_of_NM (nMPseudo_of hE hD count_extension norm_mass_assembly)
end PI.UnitaryGroupMassFormula.CntFormula.R6
