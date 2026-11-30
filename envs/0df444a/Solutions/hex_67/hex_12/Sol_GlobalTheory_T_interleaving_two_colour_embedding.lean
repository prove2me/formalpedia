-- Prove2me | solution 1 for GlobalTheory.T.interleaving_two_colour_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:06.083421+00:00
-- url     : https://prove2.me/submissions/daffcfec-0b95-4fd8-baac-3806f02dcdcd

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_a5.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbeddingStatement
import Theorems.hex_4b.hex_ce.Thm_GlobalTheory_CompanionTheory_WordProd_Intl_interleave_embeddings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {T : Type 1} {u v w : List T}, Zc.Comb.Interleave u v w → ∃ (r : Fin w.length → Fin 2) (σ₀ : Fin u.length ↪o Fin w.length) (σ₁ : Fin v.length ↪o Fin w.length), (∀ j, r j = 0 ↔ j ∈ Set.range σ₀) ∧ (∀ j, r j = 1 ↔ j ∈ Set.range σ₁) ∧ (∀ a, w.get (σ₀ a) = u.get a) ∧ (∀ a, w.get (σ₁ a) = v.get a) := by
  first | exact @GlobalTheory.CompanionTheory.WordProd.Intl.interleave_embeddings | exact GlobalTheory.CompanionTheory.WordProd.Intl.interleave_embeddings | (intros; apply GlobalTheory.CompanionTheory.WordProd.Intl.interleave_embeddings <;> assumption)
end _root_.GlobalTheory.T
