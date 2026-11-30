-- Prove2me | solution 1 for GlobalTheory.ParIndex.blockTri_blkOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:53.876629+00:00
-- url     : https://prove2.me/submissions/9b8bb4d5-4ee5-420e-a341-8528a3a53f02

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_ParIndex_blockPartitionOf_eq_twoBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace GlobalTheory.ParIndex
theorem _root_.solution {t : ℕ} (hn : n = r + t) :
    blockTri (κ := κ) (n := n) (blkOf r t) = blockTri (blk2 r) := by
  rw [blockPartitionOf_eq_twoBlock hn]
end GlobalTheory.ParIndex
