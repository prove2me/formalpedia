-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.lo_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:47.380691+00:00
-- url     : https://prove2.me/submissions/db3443bd-1f09-49ab-9d64-5106886e95e8

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {L : Matrix (Fin N) (Fin N) K} (h : IsLoUni L) :
    L.BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact (h i j).1 (OrderDual.toDual_lt_toDual.mp hij)
end GlobalTheory.LoopV.Cell
