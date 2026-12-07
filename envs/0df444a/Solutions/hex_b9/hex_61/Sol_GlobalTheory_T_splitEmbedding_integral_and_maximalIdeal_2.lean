-- Prove2me | solution 2 for GlobalTheory.T.splitEmbedding_integral_and_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:43:22.825598+00:00
-- url     : https://prove2.me/submissions/99921a7b-1e36-4b6a-ad53-1f8a9917bc9f

import Mathlib
import Definitions.hex_1b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdeal
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdealStatement
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_adicEmbedding_integral_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (τ : E →ₐ[F] v.adicCompletion F),
    (∀ a : 𝓞 E, Valued.v (τ a) ≤ 1) ∧ ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ ∀ a : 𝓞 E, a ∈ Q ↔ Valued.v (τ a) < 1 := by
  first | exact @GlobalTheory.adicEmbedding_integral_place | exact GlobalTheory.adicEmbedding_integral_place | (intros; apply GlobalTheory.adicEmbedding_integral_place <;> assumption)
end _root_.GlobalTheory.T
