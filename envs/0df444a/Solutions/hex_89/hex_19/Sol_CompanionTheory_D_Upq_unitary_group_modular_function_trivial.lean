-- Prove2me | solution 1 for CompanionTheory.D.Upq.unitary_group_modular_function_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:02.429779+00:00
-- url     : https://prove2.me/submissions/b79d146f-deb9-4acc-9f99-5bf10b1c51ff

import Mathlib
import Definitions.hex_5f.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_CoePolarExpHomeomorphComplexApply
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_e5.hex_da.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_PolarUH
import Theorems.hex_e9.hex_ae.Thm_CompanionTheory_D_Upq_unitary_group_polar_decomposition
import Theorems.hex_1c.hex_dc.Thm_PI_QuotSetU_UnitaryGroupMassFormula_maximal_compact_isCompact
import Theorems.hex_67.hex_4c.Thm_PI_QuotSetU_UnitaryGroupMassFormula_trivG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option linter.unusedSectionVars false
variable {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m ℂ}
namespace CompanionTheory.D.Upq
theorem _root_.solution : PI.QuotSetU.UnitaryGroupMassFormula.TrivG :=
  PI.QuotSetU.UnitaryGroupMassFormula.trivG_of unitary_group_polar_decomposition PI.QuotSetU.UnitaryGroupMassFormula.maximal_compact_isCompact
end CompanionTheory.D.Upq
