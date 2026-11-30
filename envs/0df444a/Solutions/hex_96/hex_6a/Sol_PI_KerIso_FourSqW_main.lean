-- Prove2me | solution 1 for PI.KerIso.FourSqW.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T10:23:49.175032+00:00
-- url     : https://prove2.me/submissions/c8179aa8-ec4d-4f1b-9ee1-b61a56fac729

import Definitions.hex_60.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FourSquareQuaternions_OrthogonalDiagonal
import Definitions.hex_6e.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FourSquareQuaternions_QmapInjective
import Definitions.hex_37.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FourSquareQuaternions_FourSqOfFromDiag
import Theorems.hex_9a.hex_fc.Thm_PI_KerIso_FourSqW_fourSq_of
import Theorems.hex_49.hex_4f.Thm_PI_KerIso_FourSqW_from_diagonal
import Theorems.hex_d1.hex_05.Thm_PI_KerIso_FourSqW_orthogonal_diagonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.KerIso PI.KerIso.FourSqW
namespace PI.KerIso.FourSqW
theorem _root_.solution : FourSq := fourSq_of orthogonal_diagonal from_diagonal
end PI.KerIso.FourSqW
