-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.Deep.of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:38:34.51364+00:00
-- url     : https://prove2.me/submissions/93a6adb5-60c1-4516-9f51-ae8affc2e49f

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_LoopV_Cover_Deep_mem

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
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {N : ℕ} (R : Finset (Fin N × Fin N))
variable {R}
namespace GlobalTheory.LoopV.Cover
namespace Deep
theorem _root_.solution (ht : ∀ a b c : Fin N, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R) :
    ∀ k a c, Deep R (k + 1) a c → Deep R k a c
  | 0, a, c, h => Deep.mem ht 1 a c h
  | k + 1, _, c, ⟨b, h1, h2⟩ => ⟨b, h1, solution ht k b c h2⟩
end Deep
end GlobalTheory.LoopV.Cover
