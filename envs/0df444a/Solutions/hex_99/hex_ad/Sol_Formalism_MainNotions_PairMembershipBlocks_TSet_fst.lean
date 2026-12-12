-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.TSet_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:39.671387+00:00
-- url     : https://prove2.me/submissions/99fc46e6-f8c0-469b-b273-6c27da96b309

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
  Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {j : ZMod J} {mm : Fin r} {t : TL J Dt.nL r} (h : t ∈ Dt.TSet j mm) : t.1 = j := by
  rcases h with ⟨l, rfl⟩ | ⟨m, _, rfl⟩ <;> rfl
end Formalism.MainNotions.PairMembershipBlocks
