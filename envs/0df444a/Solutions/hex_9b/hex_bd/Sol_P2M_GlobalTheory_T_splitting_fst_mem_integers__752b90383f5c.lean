-- Prove2me | solution 1 for P2M_GlobalTheory_T_splitting_fst_mem_integers__752b90383f5c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:30.010943+00:00
-- url     : https://prove2.me/submissions/a0dfee2f-62c0-4473-b1be-a690dd9d7f09

import Mathlib
import Definitions.hex_91.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegers
import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegersStatement
import Theorems.hex_2f.hex_4c.Thm_GlobalTheory_splitting_fst_mem_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F),
    (∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a)) →
    ∀ z ∈ Formalism.BasicNotions.intV E v, (spl z).1 ∈ v.adicCompletionIntegers F := by
  first | exact @GlobalTheory.splitting_fst_mem_integers | exact GlobalTheory.splitting_fst_mem_integers | (intros; apply GlobalTheory.splitting_fst_mem_integers <;> assumption)
end _root_.GlobalTheory.T
