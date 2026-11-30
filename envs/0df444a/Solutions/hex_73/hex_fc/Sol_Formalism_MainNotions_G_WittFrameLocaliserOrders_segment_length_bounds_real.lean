-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.segment_length_bounds_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:29.717419+00:00
-- url     : https://prove2.me/submissions/11f9e040-0951-4477-8cd5-b52187202da6

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_eb.hex_ae.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_slope_bounds_on_letters
import Theorems.hex_7a.hex_cb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_length_le_gap
import Theorems.hex_b5.hex_1e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_tops_card_pos
import Theorems.hex_82.hex_22.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_one_le_first_length
import Theorems.hex_50.hex_0c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_rank_le_segment_length
import Theorems.hex_64.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_one_le_tops_log_bound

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
      Fr.J * r ≤ Fr.TT.card →
      ∀ j x : ℤ, x ∈ Fr.letters j → ¬ Fr.IsW j x →
        (mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ (sl p Fr deg Y k j x : ℝ) ∧
          (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100 := by
  obtain ⟨C, hC, H⟩ := slope_bounds_on_letters
  refine ⟨C, hC, ?_⟩
  intro n' r _ p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hV hII hT h7 j x hx hW
  have hII' := hII
  unfold Formalism.MainNotions.SourceCleaning.HypII at hII'
  obtain ⟨g1, _, _, g4, _, g6, g7, g8, g9, g10⟩ := hII'
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hY : 1 ≤ Y := by linarith
  have hk : 1 ≤ k := by omega
  have hN := frame_tops_card_pos Fr L₁ N₁ hV (by omega)
  have hL1 := one_le_first_length p k Fr.TT.card L₁ Y (by omega) hk hN hY g7
  have hLG := first_length_le_gap Fr L₁ N₁ G' hV (by omega) g1
  have hX := one_le_tops_log_bound C hC p r Fr.TT.card k n' G' a c0 c'' cStar Y Dd (by omega) (by omega) hN hk (by omega) hY
    g8 g9 g10
  exact H n' r p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hV hII hT hX
    (rank_le_segment_length Fr L₁ N₁ hV (by omega)) hL1 hLG h7 j x hx hW
end Formalism.MainNotions.G.WittFrameLocaliserOrders
