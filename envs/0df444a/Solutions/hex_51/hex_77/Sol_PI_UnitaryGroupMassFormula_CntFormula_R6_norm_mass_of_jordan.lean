-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.norm_mass_of_jordan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:09.195307+00:00
-- url     : https://prove2.me/submissions/386f8f85-8e3c-4785-bcf4-666c58217f34

import Mathlib
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Theorems.hex_98.hex_94.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_jordan_decomposition_exists
import Theorems.hex_6b.hex_51.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_J


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution : Formalism.L2.SG.Pf.Cnt.NormMM :=
  normMM_of_J jordan_decomposition_exists
end PI.UnitaryGroupMassFormula.CntFormula.R6
