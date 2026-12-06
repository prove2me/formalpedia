-- Prove2me | solution 2 for GlobalTheory.T.valuation_le_one_of_integral_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:02.967034+00:00
-- url     : https://prove2.me/submissions/c4277a05-9f2f-4572-90d0-1700131f09ae

import Mathlib
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTrace
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Theorems.hex_22.hex_67.Thm_GlobalTheory_CodiffValPrimeW_valuation_le_one_of_mem_codiff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ B.P → ∀ c : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * c))) → w.valuation E c ≤ 1 := by
  first | exact @GlobalTheory.CodiffValPrimeW.valuation_le_one_of_mem_codiff | exact GlobalTheory.CodiffValPrimeW.valuation_le_one_of_mem_codiff | (intros; apply GlobalTheory.CodiffValPrimeW.valuation_le_one_of_mem_codiff <;> assumption)
end _root_.GlobalTheory.T
