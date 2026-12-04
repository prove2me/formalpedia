-- Prove2me | solution 1 for GlobalTheory.secondBlockDet_eq_blockDet_of_sum_partitions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:38:46.527859+00:00
-- url     : https://prove2.me/submissions/90e09688-9804-46d5-b8cd-374cae41be78

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitions
import Theorems.hex_6c.hex_96.Thm_GlobalTheory_blkOf_eq_coarse
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_twoBlocks_eq_coarse_of_add
import Theorems.hex_11.hex_97.Thm_GlobalTheory_lowerBlockDet_coarse_partition_eq_blockDet_upperTri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {κ : Type} [CommRing κ] {n r t : ℕ}, n = r + t → ∀ (g : GL (Fin n) κ) (hg : g ∈ Formalism.L2.Col.blockUT n κ r [t]),
    Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf r t) 1 g = Formalism.L2.Col.blkDet n κ (Formalism.L2.Col.coarse r [t]) 1 ⟨g, hg⟩ ∧
      Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 r) 1 g = Formalism.L2.Col.blkDet n κ (Formalism.L2.Col.coarse r [t]) 1 ⟨g, hg⟩ := by
  intro κ _ n r t hn g hg
  refine ⟨?_, ?_⟩
  · rw [blkOf_eq_coarse hn]; exact lowerBlockDet_coarse_partition_eq_blockDet_upperTri g hg
  · rw [twoBlocks_eq_coarse_of_add hn]; exact lowerBlockDet_coarse_partition_eq_blockDet_upperTri g hg
end GlobalTheory
