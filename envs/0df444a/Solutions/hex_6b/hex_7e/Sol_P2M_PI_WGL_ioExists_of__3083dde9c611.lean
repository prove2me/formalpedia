-- Prove2me | solution 1 for P2M_PI_WGL_ioExists_of__3083dde9c611
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:28.597715+00:00
-- url     : https://prove2.me/submissions/2a44fa72-0acf-421d-be9f-dd271e90aaa3

import Definitions.hex_05.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoPolDiagHw
import Definitions.hex_48.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoXiHw
import Theorems.hex_14.hex_f0.Thm_PI_WGL_capFacts_of
import Theorems.hex_e4.hex_ee.Thm_PI_WGL_ioExists_of_cap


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
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
namespace PI.WGL
theorem _root_.solution (h3 : PI.HwIrred) (h4 : PI.GTBranch) (hx : XiFacts) : IoExists :=
  ioExists_of_cap h3 h4 hx (capFacts_of h3 hx)
end PI.WGL
