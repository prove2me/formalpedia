-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.Deep.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:54.196789+00:00
-- url     : https://prove2.me/submissions/9940c085-a266-4a47-8ea3-5b3ed66c77f0

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup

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
theorem _root_.solution (j : ℕ) (b c : Fin N) (h : Deep R j b c) :
    ∀ i a, Deep R i a b → Deep R (i + j + 1) a c
  | 0, a, h' => by rw [Nat.zero_add]; exact ⟨b, h', h⟩
  | i + 1, a, ⟨d, h1, h2⟩ => by
      rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega]
      exact ⟨d, h1, solution j b c h i d h2⟩
end Deep
end GlobalTheory.LoopV.Cover
