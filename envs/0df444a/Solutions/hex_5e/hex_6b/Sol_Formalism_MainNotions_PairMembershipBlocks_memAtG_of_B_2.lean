-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.memAtG_of_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:50.719599+00:00
-- url     : https://prove2.me/submissions/4b3b269d-68f1-4896-af61-9ae975d973c0

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Theorems.hex_85.hex_80.Thm_Formalism_MainNotions_PairMembershipBlocks_blockDeg_of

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
variable (sc sL : ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  (dd : Fin n' → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (F : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : ∀ mo ∈ F.support, ∀ t, ∑ c, mo (t, c) = dd t)
    (h : MemAtB sc sL p O hk Fr deg Y N₁ G' cP dd F) : MemAtG sc sL p O hk Fr deg Y N₁ G' cP F := by
  intro J _ Dt dPl dNo ka hT rho e he nu
  by_cases hb : BlockDeg Fr p Dt.nL dd rho dPl dNo
  · exact h J Dt dPl dNo ka hT rho hb e he nu
  · have h0 : levImg Fr p hk Dt.nL rho dPl dNo F = 0 := by
      unfold levImg
      apply Finset.sum_eq_zero
      intro mo hmo
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hmo
      exact absurd (blockDeg_of Fr p hk Dt.nL dd rho dPl dNo mo h2 h3 (hdeg mo h1)) hb
    rw [h0, oneT_zero, planeCoeff_zero]
    exact XX_zero Dt
end Formalism.MainNotions.PairMembershipBlocks
