-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.Tr.exists_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:06:55.581409+00:00
-- url     : https://prove2.me/submissions/b3558636-1a98-4945-b8a4-6a207b677849

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {σ R : Type*} [CommSemiring R]
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (i : σ) (s : σ →₀ ℕ) (h : s i ≠ 0) : ∃ s', s = s' + Finsupp.single i 1 :=
  ⟨s - Finsupp.single i 1,
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩
end Formalism.MainNotions.PairMembershipBlocks.Tr
