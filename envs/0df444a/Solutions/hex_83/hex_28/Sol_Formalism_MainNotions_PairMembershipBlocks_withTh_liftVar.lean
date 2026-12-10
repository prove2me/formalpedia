-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.withTh_liftVar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T00:31:50.148783+00:00
-- url     : https://prove2.me/submissions/8f0982e3-ec09-4c8f-8551-1925e5d15e9a

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
theorem solution : (withTh Dt th thL h).liftVar = Dt.liftVar := by
  funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl

