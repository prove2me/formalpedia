-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.blockDeg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:48:09.514655+00:00
-- url     : https://prove2.me/submissions/40eaad68-ce6f-4e04-9da5-910e9c27359a

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (dd : Fin n' → ℕ) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (mo : TV n' (m + 1) →₀ ℕ) (h1 : InLow Fr p hk nL rho mo) (h2 : InBlock Fr p hk nL dPl dNo mo)
    (h3 : ∀ t, ∑ c, mo (t, c) = dd t) : BlockDeg Fr p nL dd rho dPl dNo := by
  intro x
  rw [← h3, ← h2.1 x, ← h2.2 x]
  have e : ∑ c : Fin (m + 1), mo (posOf n' (posTL Fr x), c) =
      ∑ c : Fin (r + K), mo (posOf n' (posTL Fr x), Fin.cast hk.symm c) :=
    (Fintype.sum_equiv (finCongr hk.symm) _ _ (fun c => rfl)).symm
  rw [e, Fin.sum_univ_add, Fin.sum_univ_add]
  simp_rw [← h1.1 x, ← h1.2 x]
  have hA : ∑ a, mo (plVar Fr hk nL x a) = ∑ a, mo (plVar Fr hk nL x a) % lowP Fr p x +
      ∑ a, lowP Fr p x * (mo (plVar Fr hk nL x a) / lowP Fr p x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => (Nat.mod_add_div _ _).symm)
  have hB : ∑ b, mo (noVar Fr hk nL x b) = ∑ b, mo (noVar Fr hk nL x b) % lowP Fr p x +
      ∑ b, lowP Fr p x * (mo (noVar Fr hk nL x b) / lowP Fr p x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => (Nat.mod_add_div _ _).symm)
  change _ = ∑ a, mo (plVar Fr hk nL x a) + ∑ b, mo (noVar Fr hk nL x b)
  rw [hA, hB, mul_add, Finset.mul_sum, Finset.mul_sum]
  ring
end Formalism.MainNotions.PairMembershipBlocks
