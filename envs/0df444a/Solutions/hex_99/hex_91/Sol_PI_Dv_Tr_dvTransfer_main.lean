-- Prove2me | solution 1 for PI.Dv.Tr.dvTransfer_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:04.631959+00:00
-- url     : https://prove2.me/submissions/3bbfd731-1381-4694-afd4-cec0e55b54d8

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Definitions.hex_4d.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSLat
import Definitions.hex_8e.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DvTransferMain
import Theorems.hex_0e.hex_6d.Thm_PI_Dv_Tr_degPart
import Theorems.hex_b7.hex_03.Thm_PI_Dv_Tr_muPart
import Theorems.hex_69.hex_86.Thm_PI_Dv_Tr_rankPart
import Theorems.hex_a9.hex_7f.Thm_PI_Dv_Tr_trace_formula_of_rank_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.Dv PI.Dv.Tr
namespace PI.Dv.Tr
theorem _root_.solution : PI.Dv.Conclusion4a := trace_formula_of_rank_degree rankPart degPart muPart
end PI.Dv.Tr
