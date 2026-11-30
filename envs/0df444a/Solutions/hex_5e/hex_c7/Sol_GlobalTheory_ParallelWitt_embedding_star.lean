-- Prove2me | solution 1 for GlobalTheory.ParallelWitt.embedding_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:19:28.829659+00:00
-- url     : https://prove2.me/submissions/c4f08d78-075f-4e0e-8b15-5f7fcd689742

import Mathlib
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.ParallelWitt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.ParallelWitt
theorem _root_.solution (τ : E →+* ℂ) (a : E) : τ (star a) = star (τ a) :=
  IsCMField.complexEmbedding_complexConj E τ a
end GlobalTheory.ParallelWitt
