-- Prove2me | solution 1 for PI.ScRefExists.Top.target_of_wframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:15.66787+00:00
-- url     : https://prove2.me/submissions/abe1f207-b402-4243-8c51-30c71a794d65

import Mathlib
import Definitions.hex_b7.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_ThetaSeriesExistence
import Definitions.hex_23.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_LocGlob
import Definitions.hex_93.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_GlueHoldsVar
import Definitions.hex_6f.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_GWGlue
import Definitions.hex_69.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_LocalAssemblyPrincipal
import Definitions.hex_3a.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemMain
import Definitions.hex_ea.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_TargetOfWframe
import Theorems.hex_19.hex_0a.Thm_PI_ScRefExists_GWG_chinese_remainder_gluing
import Theorems.hex_40.hex_26.Thm_PI_ScRefExists_GWG_globW_of
import Theorems.hex_30.hex_8b.Thm_PI_ScRefExists_GlueC_glue_holds_var
import Theorems.hex_07.hex_4c.Thm_PI_ScRefExists_Id_idemLift
import Theorems.hex_c1.hex_ae.Thm_PI_ScRefExists_LG_local_global_principle_alt
import Theorems.hex_05.hex_a8.Thm_PI_ScRefExists_PPA_local_assembly_principal
import Theorems.hex_4a.hex_be.Thm_PI_ScRefExists_Sk_gwpp_of
import Theorems.hex_75.hex_08.Thm_PI_ScRefExists_Sk_target_of_steps
import Theorems.hex_f3.hex_31.Thm_PI_ScRefExists_TH_theta_series_existence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ScRefExists PI.ScRefExists.Top
open PI.ScRefExists.Sk
namespace PI.ScRefExists.Top
theorem _root_.solution (h : WFrame) : PI.ScRefExists.Target :=
  target_of_steps PI.ScRefExists.GlueC.glue_holds_var PI.ScRefExists.TH.theta_series_existence
    PI.ScRefExists.Id.idemLift PI.ScRefExists.LG.local_global_principle_alt
    (PI.ScRefExists.GWG.globW_of (gwpp_of h PI.ScRefExists.PPA.local_assembly_principal)
      PI.ScRefExists.GWG.chinese_remainder_gluing)
end PI.ScRefExists.Top
