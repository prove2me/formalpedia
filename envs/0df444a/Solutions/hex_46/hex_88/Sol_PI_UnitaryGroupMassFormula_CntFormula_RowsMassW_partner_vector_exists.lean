-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.partner_vector_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:46.147189+00:00
-- url     : https://prove2.me/submissions/551757b3-1548-482d-82e8-9fe963b622d1

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
import Theorems.hex_0a.hex_51.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_partner_exists
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem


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
theorem _root_.solution : PartnerEx := by
  intro D u F0
  refine partner_exists (VS D) F0 ?_
  unfold Tn
  exact_mod_cast (D.mem u).A.T_prime.ne_zero
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
