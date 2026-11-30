-- Prove2me | solution 1 for DensInertW.isotropic_valuation_peel
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:24:22.391253+00:00
-- url     : https://prove2.me/submissions/a36322e7-aa3d-436c-ade0-fa23f271918e

import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_FinrankInfKerAddOne
import Definitions.hex_56.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_ExistsTraceNeZero
import Definitions.hex_2a.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_ValMain
import Definitions.hex_c9.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_IsoPeel
import Theorems.hex_67.hex_b7.Thm_DensInertW_isoPeel_of_valCount
import Theorems.hex_6a.hex_ba.Thm_DensInertW_valuation_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module
noncomputable section
open DensInertW
open DensInertW.Sub
namespace DensInertW
theorem _root_.solution : IsoPeel := isoPeel_of_valCount valuation_count
end DensInertW
