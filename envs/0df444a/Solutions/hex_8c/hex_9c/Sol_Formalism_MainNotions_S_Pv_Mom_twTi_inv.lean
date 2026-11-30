-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twTi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:46:17.181829+00:00
-- url     : https://prove2.me/submissions/986f81bd-168f-492f-a67c-c58b597c2d61

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_68.hex_bd.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mul_twT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution : (twTi k r)⁻¹ = twT k r := Matrix.inv_eq_right_inv twTi_mul_twT
end Formalism.MainNotions.S.Pv.Mom
