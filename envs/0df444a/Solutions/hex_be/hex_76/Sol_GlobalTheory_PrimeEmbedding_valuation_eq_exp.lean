-- Prove2me | solution 1 for GlobalTheory.PrimeEmbedding.valuation_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:27:48.52126+00:00
-- url     : https://prove2.me/submissions/77f982fa-666e-4539-bbb3-1a62cac563a9

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_79.hex_d6.Thm_GlobalTheory_ZH_TestMap_ne_zero_iff
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.PrimeEmbedding
namespace GlobalTheory.PrimeEmbedding
theorem _root_.solution {L : Type} [Field L] [NumberField L] (𝔓 : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) : 𝔓.valuation L z = WithZero.exp (-vAdd 𝔓 z) := by
  unfold vAdd
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)]
end GlobalTheory.PrimeEmbedding
