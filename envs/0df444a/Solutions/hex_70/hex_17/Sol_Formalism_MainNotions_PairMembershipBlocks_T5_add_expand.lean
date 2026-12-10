-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.add_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:59.076822+00:00
-- url     : https://prove2.me/submissions/69ddfdf6-ac85-451e-a054-40f46fc6dd8b

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution {R M : Type*} [CommSemiring R] [AddCommMonoid M] (f : MvPolynomial σ R → M) (h0 : f 0 = 0)
    (hadd : ∀ x y, f (x + y) = f x + f y) (P : MvPolynomial σ R) :
    f P = ∑ a ∈ P.support, f (monomial a (P.coeff a)) := by
  have h := map_sum (AddMonoidHom.mk ⟨f, h0⟩ hadd) (fun a => monomial a (P.coeff a)) P.support
  conv_lhs => rw [P.as_sum]
  exact h
end Formalism.MainNotions.PairMembershipBlocks.T5
