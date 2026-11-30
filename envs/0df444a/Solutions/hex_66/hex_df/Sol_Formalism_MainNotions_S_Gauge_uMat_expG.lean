-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.uMat_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:00:05.879248+00:00
-- url     : https://prove2.me/submissions/c44b6b04-5020-4df2-a899-388964e224d8

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge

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
theorem _root_.solution (ε : Fin n → Bool) (x : gLie ε) :
    uMat (expG ε x) = NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) :=
  (exists_uMat ε x).choose_spec
end Formalism.MainNotions.S.Gauge
