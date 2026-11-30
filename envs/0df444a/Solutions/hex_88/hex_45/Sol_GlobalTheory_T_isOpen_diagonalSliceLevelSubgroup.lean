-- Prove2me | solution 1 for GlobalTheory.T.isOpen_diagonalSliceLevelSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:59:16.881596+00:00
-- url     : https://prove2.me/submissions/4a18e85a-d121-42c7-bbea-2c3c435baf6c

import Mathlib
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenDiagonalSliceLevelSubgroup
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenDiagonalSliceLevelSubgroupStatement
import Theorems.hex_68.hex_19.Thm_GlobalTheory_SliceTwo_isOpen_levelSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a r : ℕ) (hr : r ≤ a) (t : GL (Fin a) (Af E)) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → IsOpen (GlobalTheory.SliceTwo.levelSub hr t L : Set (GL (Fin (a - r)) (Af E))) := by
  first | exact @GlobalTheory.SliceTwo.isOpen_levelSub | exact GlobalTheory.SliceTwo.isOpen_levelSub | (intros; apply GlobalTheory.SliceTwo.isOpen_levelSub <;> assumption)
end _root_.GlobalTheory.T
