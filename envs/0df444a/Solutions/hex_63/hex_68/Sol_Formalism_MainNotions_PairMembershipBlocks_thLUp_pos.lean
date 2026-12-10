-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.thLUp_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:23.31741+00:00
-- url     : https://prove2.me/submissions/4d4c2239-34b9-4a70-a066-9679607837e7

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Theorems.hex_8b.hex_b4.Thm_Formalism_MainNotions_PairMembershipBlocks_touch_cost_nonneg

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (K : ℕ) [NeZero K]
  (Dt : SignedChainData p O r J)
variable {Fr p deg Y k mS K Dt}
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {s : Fin n'} {thL : ZMod J → Fin r → ℝ} (h : ∀ j (mm : Fin r), mm.val + 2 ≤ r → 0 < thL j mm) :
    ∀ j (mm : Fin r), mm.val + 2 ≤ r → 0 < thLUp Fr Dt s thL j mm := by
  intro j mm hm
  have := h j mm hm
  have := touch_cost_nonneg Fr s (segZ j) (Dt.nL j + (r - 1 - mm.val))
  unfold thLUp
  linarith
end Formalism.MainNotions.PairMembershipBlocks
