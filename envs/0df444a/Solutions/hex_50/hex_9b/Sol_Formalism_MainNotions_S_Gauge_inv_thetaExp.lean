-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.inv_thetaExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:04:46.045937+00:00
-- url     : https://prove2.me/submissions/aeafe9c4-50d0-4a2f-97cb-c89f4dabf706

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (t : EuclideanSpace ℝ (Fin (dimL ε))) :
    (Matrix.of (thetaExp ε t))⁻¹ = NormedSpace.exp (-(linT ε t)) := by
  rw [Matrix.exp_neg, of_thetaExp]
end Formalism.MainNotions.S.Gauge
