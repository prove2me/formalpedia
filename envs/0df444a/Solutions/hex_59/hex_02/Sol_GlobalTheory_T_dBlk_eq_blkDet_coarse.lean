-- Prove2me | solution 1 for GlobalTheory.T.dBlk_eq_blkDet_coarse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:29.225621+00:00
-- url     : https://prove2.me/submissions/27519b04-69b6-4ad7-9c81-90335a9d8cb0

import Mathlib
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitions
import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Theorems.hex_73.hex_1d.Thm_GlobalTheory_secondBlockDet_eq_blockDet_of_sum_partitions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {κ : Type} [CommRing κ] {n r t : ℕ}, n = r + t → ∀ (g : GL (Fin n) κ) (hg : g ∈ Formalism.L2.Col.blockUT n κ r [t]),
    Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf r t) 1 g = Formalism.L2.Col.blkDet n κ (Formalism.L2.Col.coarse r [t]) 1 ⟨g, hg⟩ ∧
      Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 r) 1 g = Formalism.L2.Col.blkDet n κ (Formalism.L2.Col.coarse r [t]) 1 ⟨g, hg⟩ := by
  first | exact @GlobalTheory.secondBlockDet_eq_blockDet_of_sum_partitions | exact GlobalTheory.secondBlockDet_eq_blockDet_of_sum_partitions | (intros; apply GlobalTheory.secondBlockDet_eq_blockDet_of_sum_partitions <;> assumption)
end _root_.GlobalTheory.T
