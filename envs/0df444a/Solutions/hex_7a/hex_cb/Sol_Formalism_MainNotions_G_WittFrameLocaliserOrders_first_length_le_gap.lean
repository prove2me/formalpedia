-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.first_length_le_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:59.560582+00:00
-- url     : https://prove2.me/submissions/c5a85868-c3ec-495a-8a38-bb08c0cd4dba

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_22.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_oldest_mem_segment_letters
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone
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
theorem _root_.solution {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (L₁ N₁ G' : ℕ) (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r)
    (g1 : ∀ j : ℤ, zF Fr j - Fr.fr (j - 1) 0 ≤ G') : L₁ ≤ G' := by
  have h4 := hV.2.2.2.1 ((0 : ℤ) - 1)
  rw [sub_add_cancel] at h4
  have hm0 := frame_row_monotone Fr L₁ N₁ hV 0 (r - 1) (by omega)
  have hm1 := frame_row_monotone Fr L₁ N₁ hV ((0 : ℤ) - 1) (r - 1) (by omega)
  have hx : Fr.fr 0 (r - 1) ∈ Fr.letters 0 := by
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, (hV.2.2.2.2.1 0 (r - 1) (by omega)).1⟩
  have hW : ¬ Fr.IsW 0 (Fr.fr 0 (r - 1)) := by
    unfold Frames.IsW
    omega
  have h9 := hV.2.2.2.2.2.2.2.2 0 _ hx hW
  have hy := oldest_mem_segment_letters Fr L₁ N₁ hV hr 0 _ hx hW
  unfold Frames.letters at hy
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  have h1 := g1 0
  unfold zF at h1
  omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
