-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.sigOK_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:36:55.181107+00:00
-- url     : https://prove2.me/submissions/1f51041e-bd00-4e9b-bd29-b15f3b2f4c63

import Mathlib
import Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
import Definitions.hex_61.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_TermsAtFiniteOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (D : D7) : (VS D).SigOK := D.sp.Y_sig 0
end PI.TermsAtPtFiniteW
