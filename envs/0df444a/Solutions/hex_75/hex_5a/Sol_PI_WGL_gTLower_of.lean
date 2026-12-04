-- Prove2me | solution 1 for PI.WGL.gTLower_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:11:49.421311+00:00
-- url     : https://prove2.me/submissions/142939d2-a7dd-4f61-ba11-2648c788ea64

import Definitions.hex_f7.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_Assembly
import Definitions.hex_84.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionNum
import Definitions.hex_e7.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionXi
import Definitions.hex_7c.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionIo
import Definitions.hex_14.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_Capelli2_2
import Definitions.hex_54.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionLift
import Definitions.hex_bb.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionAdj
import Definitions.hex_6c.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionBrInt
import Definitions.hex_2d.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_GTLowerOf
import Theorems.hex_b6.hex_dc.Thm_PI_WGL_adjointBr_of
import Theorems.hex_33.hex_45.Thm_PI_WGL_brIntegral_of
import Theorems.hex_92.hex_cf.Thm_PI_WGL_capelli_scalar_identity
import Theorems.hex_d3.hex_cf.Thm_PI_WGL_gTLower_of_steps
import Theorems.hex_ec.hex_bc.Thm_PI_WGL_ioExists_of
import Theorems.hex_ee.hex_34.Thm_PI_WGL_ioIntegral_of
import Theorems.hex_13.hex_64.Thm_PI_WGL_liftMod_of
import Theorems.hex_34.hex_27.Thm_PI_WGL_numbers_dominant_large
import Theorems.hex_78.hex_a1.Thm_PI_WGL_scalar_vanishing_criterion
import Theorems.hex_48.hex_c3.Thm_PI_WGL_xi_coefficient_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
namespace PI.WGL
theorem _root_.solution (h2 : Formalism.BasicNotions.FactDelDualNabla) (h3 : PI.HwIrred) (h4 : PI.GTBranch)
    (h5 : PI.SchurFock) : PI.GTLower := by
  have hN : Numbers := numbers_dominant_large
  have hX : XiFacts := xi_coefficient_facts
  have hZ : CapelliZ := capelli_scalar_identity
  have hV : ZScalarVanish := scalar_vanishing_criterion
  exact gTLower_of_steps hN hX (ioExists_of h3 h4 hX)
    (ioIntegral_of hZ (liftMod_of h3 h4 hZ hV hN hX) hV)
    (adjointBr_of h3 h5 hN hX) (brIntegral_of h2 h3)
end PI.WGL
