-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Fdig_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:21:56.390556+00:00
-- url     : https://prove2.me/submissions/72da3784-71a0-4038-9662-d376d960c553

import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
variable (j0 : ZMod J) (m0 a0 : Fin r) (hP : 0 < Dt.P j0 m0) (rho : (ZMod J × Fin r) × Fin r → ℕ)
include hP
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (h : Dt.P j0 m0 ≤ rho ((j0, m0), a0)) (H : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) :
    Dt.Fdig rho H = 0 := by
  unfold SignedChainData.Fdig
  apply Finset.sum_eq_zero
  intro mo hmo
  have h3 := (Finset.mem_filter.1 hmo).2 j0 m0 a0
  have h4 := Nat.mod_lt (mo (⟨j0, Sum.inr m0⟩, a0)) hP
  omega
end Formalism.MainNotions.PairMembershipBlocks
