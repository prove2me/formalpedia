-- Prove2me | solution 1 for PI.ProdFormulaE.Assemble.prodFormulaE_of_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:03:45.977905+00:00
-- url     : https://prove2.me/submissions/52aa533d-321b-4aef-99c8-0b03e774a421

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_7c.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_ProdFormulaEOf
import Definitions.hex_4a.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormSt
import Definitions.hex_f4.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_SumLocalTrace
import Definitions.hex_d1.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormTraceLeOne
import Definitions.hex_cd.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_ResChar
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_Assemble
import Theorems.hex_81.hex_54.Thm_PI_ProdFormulaE_ResCharP_eq_iff_mem_asIdeal
import Theorems.hex_bb.hex_31.Thm_PI_ProdFormulaE_Top_prodFormulaE_of
import Theorems.hex_2d.hex_dc.Thm_PI_ProdFormulaE_TrIntP_norm_trace_le_one
import Theorems.hex_22.hex_8d.Thm_PI_ProdFormulaE_Tr_sumLocalTrace
import Theorems.hex_e8.hex_8a.Thm_PI_ProdFormulaE_modulus_eq_finitePlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ProdFormulaE PI.ProdFormulaE.Assemble
namespace PI.ProdFormulaE.Assemble
theorem _root_.solution (hH : St.HaarAlg) : PI.ProdFormulaE.ProdFormulaE :=
  Top.prodFormulaE_of hH modulus_eq_finitePlace Tr.sumLocalTrace TrIntP.norm_trace_le_one ResCharP.eq_iff_mem_asIdeal
end PI.ProdFormulaE.Assemble
