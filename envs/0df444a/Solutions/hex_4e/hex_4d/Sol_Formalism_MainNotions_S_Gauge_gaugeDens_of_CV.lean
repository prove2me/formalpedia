-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.gaugeDens_of_CV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:41:05.561924+00:00
-- url     : https://prove2.me/submissions/9a963ec4-4087-4698-a1b6-4af441c6ff0d

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_f3.hex_33.Thm_Formalism_MainNotions_S_Gauge_gaugeU_eq
import Theorems.hex_60.hex_1e.Thm_Formalism_MainNotions_S_Gauge_tendsto_ratioAt_of_CV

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
theorem _root_.solution {ε : Fin n → Bool} (h : GaugeCV ε) : GaugeDens ε := by
  obtain ⟨c, hc, hcv⟩ := h
  have ht := tendsto_ratioAt_of_CV hc hcv
  have he := gaugeU_eq ht
  exact ⟨he ▸ ht, he ▸ hc⟩
end Formalism.MainNotions.S.Gauge
