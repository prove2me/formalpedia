-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.no_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:22:46.482536+00:00
-- url     : https://prove2.me/submissions/4dc4c7f3-6fd6-4740-86b0-0e4947f3bb8e

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_a9.hex_c7.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_euler_mon
import Theorems.hex_eb.hex_9d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_oneT_monomial
import Theorems.hex_78.hex_58.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_double_monomial_apply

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {σ τ Kf : Type} [Field Kf] (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : Kf) (i : τ) :
    oneT (mulN i * derN i) (mono2 a b c) = mono2 a b ((b i : Kf) * c) := by
  rw [double_monomial_apply, oneT_monomial, double_monomial_apply]
  congr 1
  show X i * pderiv i (monomial b c) = _
  rw [euler_mon, nsmul_eq_mul]
end Formalism.MainNotions.PairMembershipBlocks.Tr
