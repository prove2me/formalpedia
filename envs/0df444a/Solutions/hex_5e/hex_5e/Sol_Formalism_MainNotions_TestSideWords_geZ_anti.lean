-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.geZ_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:40.856142+00:00
-- url     : https://prove2.me/submissions/a688f876-9323-419b-94c7-bfb7a72dbc4e

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff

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
variable (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution {x : WithTop ℤ} {t t' : ℝ} (h : t' ≤ t) (hx : geZ x t) : geZ x t' := by
  intro k hk
  exact h.trans (hx k hk)
end Formalism.MainNotions.TestSideWords
