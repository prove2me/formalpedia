-- Prove2me | solution 1 for GlobalTheory.T.mem_blockTri_blkOf_and_blk2_iff_mem_blockUT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:24.691242+00:00
-- url     : https://prove2.me/submissions/7f1093c6-61ed-41b8-b45c-197b4339bc40

import Mathlib
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlock
import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Theorems.hex_47.hex_c6.Thm_GlobalTheory_blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks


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
theorem _root_.solution : ∀ {κ : Type} [CommRing κ] {n r t : ℕ}, n = r + t → ∀ g : GL (Fin n) κ,
    (g ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t) ↔ g ∈ Formalism.L2.Col.blockUT n κ r [t]) ∧
      (g ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) ↔ g ∈ Formalism.L2.Col.blockUT n κ r [t]) := by
  first | exact @GlobalTheory.blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks | exact GlobalTheory.blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks | (intros; apply GlobalTheory.blockTriangular_blockIndexOf_iff_colBlockUT_twoBlocks <;> assumption)
end _root_.GlobalTheory.T
