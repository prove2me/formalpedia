-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.continuous_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:56:51.957133+00:00
-- url     : https://prove2.me/submissions/a49e6100-11bb-4ad9-975e-26a9960c7520

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_38.hex_e6.Thm_Formalism_MainNotions_S_Gauge_continuous_unrealify
import Theorems.hex_00.hex_b8.Thm_Formalism_MainNotions_S_Gauge_continuous_expM
import Theorems.hex_66.hex_df.Thm_Formalism_MainNotions_S_Gauge_uMat_expG
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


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
theorem _root_.solution (ε : Fin n → Bool) : Continuous (expG ε) := by
  rw [(Formalism.REAL.isClosedEmbeddingMatrix n ε).1.isInducing.continuous_iff]
  have : ((fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) ∘ expG ε) =
      fun x : gLie ε => NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) := by
    funext x; exact uMat_expG ε x
  rw [this]
  exact continuous_expM.comp (continuous_unrealify.comp continuous_subtype_val)
end Formalism.MainNotions.S.Gauge
