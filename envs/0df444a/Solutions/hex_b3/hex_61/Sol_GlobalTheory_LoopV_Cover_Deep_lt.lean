-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.Deep.lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:51:11.436407+00:00
-- url     : https://prove2.me/submissions/2141d16e-a30b-49ef-80b6-96cbf1555b7b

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
theorem _root_.solution (hl : ∀ q ∈ R, q.1 < q.2) : ∀ k a c, Deep R k a c → (a : ℕ) + k < c
  | 0, a, c, h => hl (a, c) h
  | k + 1, a, c, ⟨b, h1, h2⟩ => by
      have := solution hl k b c h2
      have : (a : ℕ) < b := hl (a, b) h1
      omega
end Deep
end GlobalTheory.LoopV.Cover
