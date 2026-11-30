-- Prove2me | solution 1 for GlobalTheory.LoopV.ExpGroup.strUp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:32:44.494777+00:00
-- url     : https://prove2.me/submissions/84264128-b581-405a-a81a-1e38bad953cf

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer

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
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.ExpGroup
theorem _root_.solution {x : Matrix (Fin N) (Fin N) K} : StrUp x ↔ x ∈ fil K N 1 := by
  constructor
  · intro h i j hij
    exact h i j (Fin.le_iff_val_le_val.mpr (by omega))
  · intro h i j hij
    exact h i j (by have := Fin.le_iff_val_le_val.mp hij; omega)
end GlobalTheory.LoopV.ExpGroup
