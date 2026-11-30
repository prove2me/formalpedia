-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.restFrames_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:50.497156+00:00
-- url     : https://prove2.me/submissions/37702797-8acf-4a6b-b45b-a8b7da54db67

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
import Theorems.hex_fd.hex_c9.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_frames
import Theorems.hex_0d.hex_2a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_letters_card
import Theorems.hex_4b.hex_09.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_oldest_far
import Theorems.hex_1b.hex_54.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_gap_mono
import Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_toNat_lt
import Theorems.hex_ed.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_unfold_card
import Theorems.hex_ec.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_vectors_before
import Theorems.hex_f6.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_seq
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
open Finset Classical Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) : RestFrames D := by
  intro n' _ TT r L₁ L₂ u M₀ G' N₁ h hn hr
  obtain ⟨c0, c1, c2, c3⟩ := bc_hyps h
  obtain ⟨hL, hLu, hG, h3, hA, hTiles, hInt⟩ := h
  have hell : 0 < (6 * r + 1) * u := Nat.mul_pos (by omega) c0
  have hMt : M₀ + 1 < n' / ((6 * r + 1) * u) := by
    have h1 : (M₀ + 2) * ((6 * r + 1) * u) ≤ n' := by
      have h2 : (M₀ + 2) * ((6 * r + 1) * u) ≤ (M₀ + 5) * ((6 * r + 1) * u) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hell).2 h1
  obtain ⟨J, B, sidx, hS⟩ := bf_seq TT r u M₀ hn c0 hTiles hMt
  obtain ⟨F, hTT, v1, v2, v3, v4, v5, v6, v7, t1, t2, t3, t4, t5⟩ := bc_frames TT r u L₂ G' M₀ J B sidx hr c0 hLu
    (by rw [hG]; exact Nat.mul_le_mul_right _ (by omega)) hS
  subst hTT
  have hI : ∀ y : ℤ, ((Finset.Ico y (y + L₂)).filter fun t => posOf n' t ∈ F.TT).card ≤ r - 1 :=
    fun y => le_trans (bd_unfold_card F.TT y L₂ (by omega)) (hA _ (bd_toNat_lt y))
  have hcardL := fun j => bc_letters_card F G' N₁ (by omega) hInt j (t3 j)
  exact ⟨F, rfl, ⟨v1, v2, v3, v4, v5, v6,
      fun j => ⟨(v7 j).1, fun x hx hc => ⟨(v7 j).2 x hx hc, bd_gap_mono F hL (t4 j x hx hc)⟩,
        bd_gap_mono F hL (t5 j)⟩,
      hcardL,
      fun j x _ hw => bc_oldest_far F L₁ L₂ (by omega) hL hI j x
        (bd_vectors_before F (by omega) v3 v4 v5 j x hw)⟩,
    t1, t2, fun j => ⟨t3 j, hcardL j⟩, t4, t5⟩
end Formalism.MainNotions.G.TopChoiceBounds
