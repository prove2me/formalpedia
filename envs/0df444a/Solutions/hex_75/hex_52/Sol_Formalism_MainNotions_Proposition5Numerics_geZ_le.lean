-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.geZ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:43.453698+00:00
-- url     : https://prove2.me/submissions/2e1ab104-b98b-4055-aa3c-06921a702e58

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n']
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {x : WithTop ℤ} {s t : ℝ} (h : s ≤ t) (hx : geZ x t) : geZ x s := by
  intro k hk
  exact h.trans (hx k hk)
end Formalism.MainNotions.Proposition5Numerics
