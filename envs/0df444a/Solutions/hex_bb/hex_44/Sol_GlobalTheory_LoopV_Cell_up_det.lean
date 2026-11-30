-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.up_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:50:35.299162+00:00
-- url     : https://prove2.me/submissions/3e864e94-87c2-4518-97d3-fd0613d1a957

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_c4.hex_38.Thm_GlobalTheory_LoopV_Cell_up_tri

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
theorem _root_.solution {U : Matrix (Fin N) (Fin N) K} (h : IsUpUni U) : IsUnit U.det := by
  rw [Matrix.det_of_isUpperTriangular (up_tri h), Finset.prod_eq_one (fun i _ => (h i i).2 rfl)]
  exact isUnit_one
end GlobalTheory.LoopV.Cell
