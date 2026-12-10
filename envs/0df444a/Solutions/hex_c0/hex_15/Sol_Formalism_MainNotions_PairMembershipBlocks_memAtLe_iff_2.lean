-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.memAtLe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:11.663484+00:00
-- url     : https://prove2.me/submissions/30ba5949-dff2-485b-9a5f-bf56a667a75b

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
import Theorems.hex_e5.hex_3d.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_normE
import Theorems.hex_e1.hex_e2.Thm_Formalism_MainNotions_PairMembershipBlocks_updD_XX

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
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (sc sL : ℝ) (loss : ℤ → ℕ → ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ)
    (Y : ℝ) (N₁ G' cP : ℕ) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    MemAtLe sc sL loss p O hk Fr deg Y N₁ G' cP F ↔
      ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), Base Fr p Dt → MemLev sc sL loss p O hk Fr deg Y N₁ G' cP Dt F := by
  constructor
  · intro h J _ Dt hB dPl dNo ka th thL hpos hT rho e he nu
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
    exact updD_XX Dt dPl th thL hpos _ (h J (updD Dt dPl th thL hpos) dPl dNo ka ⟨b1, b2, b3, rfl, b4, b5, b6, hT.1, hT.2⟩ rho e
      (by rw [updD_normE]; exact he) nu)
  · intro h J _ Dt dPl dNo ka hT rho e he nu
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hT
    subst t4
    exact h J Dt ⟨t1, t2, t3, t5, t6, t7⟩ Dt.d dNo ka Dt.th Dt.thL Dt.thL_pos ⟨t8, t9⟩ rho e he nu
end Formalism.MainNotions.PairMembershipBlocks
