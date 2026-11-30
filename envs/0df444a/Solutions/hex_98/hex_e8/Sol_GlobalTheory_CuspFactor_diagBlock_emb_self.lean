-- Prove2me | solution 1 for GlobalTheory.CuspFactor.diagBlock_emb_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:12:47.526203+00:00
-- url     : https://prove2.me/submissions/a522d176-3252-483d-a876-cace41683965

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_7f.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockMat_in


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.CuspFactor
theorem _root_.solution (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : Fintype.card (BlockEmbeddingFactors.Block b c) = d)
    (g : GL (Fin d) F) : diagBlock b c (BlockEmbeddingFactors.blockEmb b c h g) = BlockEmbeddingFactors.toBlock b c h g := by
  ext i j
  exact BlockEmbeddingFactors.blockMat_in b c _ i j
end GlobalTheory.CuspFactor
