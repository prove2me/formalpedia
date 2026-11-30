-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.rank_le_segment_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:44:26.103862+00:00
-- url     : https://prove2.me/submissions/44d36115-07a5-4c83-ae50-8be696d91a20

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone
import Theorems.hex_3b.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entries_strictMono
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) :
    r ≤ N₁ := by
  have h4 := hV.2.2.2.1 ((0 : ℤ) - 1)
  rw [sub_add_cancel] at h4
  have hm1 := frame_row_monotone Fr L₁ N₁ hV ((0 : ℤ) - 1) (r - 1) (by omega)
  have hcard : (Finset.range r).card ≤ (Fr.letters 0).card := by
    apply Finset.card_le_card_of_injOn (fun i => Fr.fr 0 i)
    · intro i hi
      have hi' : i < r := Finset.mem_range.1 hi
      have hm0 := frame_row_monotone Fr L₁ N₁ hV 0 i hi'
      have hup : Fr.fr 0 i ≤ Fr.fr 0 (r - 1) := by
        rcases Nat.lt_or_ge i (r - 1) with h | h
        · exact le_of_lt (frame_entries_strictMono Fr L₁ N₁ hV 0 i (r - 1) h (by omega))
        · have : i = r - 1 := by omega
          rw [this]
      show Fr.fr 0 i ∈ Fr.letters 0
      unfold Frames.letters
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hup⟩, (hV.2.2.2.2.1 0 i hi').1⟩
    · intro i hi i' hi' he
      have h1 : i < r := Finset.mem_range.1 hi
      have h2 : i' < r := Finset.mem_range.1 hi'
      have he' : Fr.fr 0 i = Fr.fr 0 i' := he
      rcases Nat.lt_trichotomy i i' with h | h | h
      · have := frame_entries_strictMono Fr L₁ N₁ hV 0 i i' h h2; omega
      · exact h
      · have := frame_entries_strictMono Fr L₁ N₁ hV 0 i' i h h1; omega
  rw [Finset.card_range] at hcard
  exact le_trans hcard (hV.2.2.2.2.2.2.2.1 0)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
