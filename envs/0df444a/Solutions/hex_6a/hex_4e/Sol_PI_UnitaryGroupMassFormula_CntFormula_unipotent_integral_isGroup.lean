-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.unipotent_integral_isGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:08.568728+00:00
-- url     : https://prove2.me/submissions/417ea123-e587-4c01-8deb-bdff8af91f83

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Theorems.hex_d3.hex_da.Thm_PI_UnitaryGroupMassFormula_CntFormula_refl_mem_unipotentIntegral
import Theorems.hex_a2.hex_7f.Thm_PI_UnitaryGroupMassFormula_CntFormula_symm_mem_unipotentIntegral
import Theorems.hex_82.hex_48.Thm_PI_UnitaryGroupMassFormula_CntFormula_trans_mem_unipotentIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : UnipotentIntegralIsGroup := by
  intro D T F0 Λ
  exact ⟨refl_mem_unipotentIntegral F0 Λ, fun n hn => symm_mem_unipotentIntegral F0 Λ n hn,
    fun n hn m hm => trans_mem_unipotentIntegral F0 Λ n m hn hm⟩
end PI.UnitaryGroupMassFormula.CntFormula
