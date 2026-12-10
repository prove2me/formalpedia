-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.withTh_Fdig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T00:29:57.047213+00:00
-- url     : https://prove2.me/submissions/bd2044a4-7fd4-4e2e-9f34-52c6815514a9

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
theorem solution (rho F) : (withTh Dt th thL h).Fdig rho F = Dt.Fdig rho F := by
  have h1 : (withTh Dt th thL h).liftVar = Dt.liftVar := by
    funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
  have h2 : (withTh Dt th thL h).liftExp = Dt.liftExp := by
    funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
  unfold SignedChainData.Fdig
  rw [h1, h2]
  rfl
