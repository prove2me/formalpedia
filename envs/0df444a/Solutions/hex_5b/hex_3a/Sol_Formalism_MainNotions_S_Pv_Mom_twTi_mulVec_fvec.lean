-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twTi_mulVec_fvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:52.630134+00:00
-- url     : https://prove2.me/submissions/8d3feb75-d00d-4295-9dd2-b74e6f5e8b42

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_ba.hex_b1.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mulVec_Wb
import Theorems.hex_73.hex_7c.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mulVec_bvec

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (a : Fin (r + 1)) :
    twTi k r *ᵥ fvec k r z a = sA k r a • fvec k r z a := by
  unfold fvec sA
  split_ifs
  · exact twTi_mulVec_bvec _
  · rw [twTi_mulVec_Wb hz, one_smul]
end Formalism.MainNotions.S.Pv.Mom
