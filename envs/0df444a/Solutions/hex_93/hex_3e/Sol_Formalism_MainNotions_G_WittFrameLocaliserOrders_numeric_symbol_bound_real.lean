-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.numeric_symbol_bound_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:03.505715+00:00
-- url     : https://prove2.me/submissions/34cbafd4-27fd-4c47-bf9b-4331e6ee8885

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1d.hex_2e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_symbol_valuation_margin
import Theorems.hex_db.hex_e6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_level_degree_nonneg
import Theorems.hex_73.hex_fc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_length_bounds_real
import Theorems.hex_ee.hex_13.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_count_mul_le_tops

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n' r : ℕ) [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ)
      (c0 c'' cStar : ℕ) (Dd : ℝ), 13 ≤ p → 2 ≤ r → Fr.Valid L₁ N₁ →
      Formalism.MainNotions.SourceCleaning.HypII C (C + 1) C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd → TwistBound p Fr (p ^ G') →
      ∀ j x : ℤ, x ∈ Fr.letters j → ¬ Fr.IsW j x →
        ((mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ (sl p Fr deg Y k j x : ℝ) ∧
          (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100) ∧
        ∀ B' val : ℝ, B' ≤ Bo p Fr deg j x / 80 → Bo p Fr deg j x / 2 - sl p Fr deg Y k j x ≤ val →
          Bo p Fr deg j x / 4 + (mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ val - B' ∧
            (mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ Bo p Fr deg j x / 4 := by
  obtain ⟨C, hC, H⟩ := segment_length_bounds_real
  refine ⟨C, hC, ?_⟩
  intro n' r _ p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hV hII hT j x hx hW
  obtain ⟨h1, h2⟩ := H n' r p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hV hII hT
    (frame_count_mul_le_tops Fr L₁ N₁ hV (by omega)) j x hx hW
  refine ⟨⟨h1, h2⟩, fun B' val hB' hval => ?_⟩
  exact symbol_valuation_margin p Fr deg Y k j x B' _ val (level_degree_nonneg p Fr deg j x) hB' h2 h1 hval
end Formalism.MainNotions.G.WittFrameLocaliserOrders
