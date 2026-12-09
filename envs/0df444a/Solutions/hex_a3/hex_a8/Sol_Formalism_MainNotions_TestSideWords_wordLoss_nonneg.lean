-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.wordLoss_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:40:24.41487+00:00
-- url     : https://prove2.me/submissions/f41ffddc-68f2-4fff-b0a8-f6bc30fbd48c

import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution {n' r k : ℕ} [NeZero n'] (Fr : Frames n' r) (l : List (Fin n' × (Fin k × Fin k))) (jz : ℤ)
    (u : ℕ) : 0 ≤ wordLoss Fr l jz u := by
  unfold wordLoss
  apply List.sum_nonneg
  intro c hc
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
  unfold opCost
  split_ifs <;> norm_num
end Formalism.MainNotions.TestSideWords
