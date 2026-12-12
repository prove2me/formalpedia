-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.psiExpP_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:12.41862+00:00
-- url     : https://prove2.me/submissions/fc2bb044-fa38-4061-bd11-b3a8a92c5467

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_1b.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_PlMonPsiExpPAdd
import Theorems.hex_e5.hex_fd.Thm_Formalism_MainNotions_NormalSetCounting_plVar_inj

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
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
variable {Fr nL}
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution {L₁ N₁ : ℕ} (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J)
    (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (a : TL J nL r × Fin r →₀ ℕ) (x : TL J nL r) (a' : Fin r) :
    psiExpP Fr p hk nL a (plVar Fr hk nL x a') = lowP Fr p x * a (x, a') := by
  unfold psiExpP
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (x, a')]
  · rw [Finsupp.single_eq_same]
  · intro v _ hv
    rw [Finsupp.single_apply, if_neg]
    intro h
    obtain ⟨e1, e2⟩ := plVar_inj hk hV hr hJ hnL h
    exact hv (Prod.ext e1 e2)
  · intro _
    rw [mul_zero, Finsupp.single_zero, Finsupp.zero_apply]
end Formalism.MainNotions.NormalSetCounting
