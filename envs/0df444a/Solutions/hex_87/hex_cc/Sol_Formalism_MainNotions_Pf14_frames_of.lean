-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.frames_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:27.890479+00:00
-- url     : https://prove2.me/submissions/1520dd01-fa7e-4c74-95fd-de2329d9e7a2

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Theorems.hex_13.hex_3d.Thm_Formalism_MainNotions_Pf14_de_pos_of
import Theorems.hex_1b.hex_54.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_gap_mono
import Theorems.hex_54.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_goodU_pos
import Theorems.hex_f6.hex_d9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_letters_card
import Theorems.hex_f2.hex_b1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_oldest_far
import Theorems.hex_c3.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_interval
import Theorems.hex_ec.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_vectors_before
import Theorems.hex_0a.hex_e2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_frames
import Theorems.hex_f6.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_seq
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
import Theorems.hex_3f.hex_6f.Thm_P2M_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_U_le_G__14b52c4fbb57


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r L₁ L₂ : ℕ) (de h x : ℝ) (hn : Even n')
    (hr : 2 ≤ r) (hL1 : 1 ≤ L₁) (hO : tableLineDegreeFive.OrbitHyp n' TT r L₁ L₂ de h x) :
    ∃ F : Frames n' r, FramesOK TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) F := by
  obtain ⟨hgood, hL12, hLu, h3G⟩ := hO
  have hde : 0 < de := de_pos_of hLu
  have hg := hgood
  obtain ⟨_, hTiles, _⟩ := hgood
  have hu : 1 ≤ goodU de := bd_goodU_pos hde
  have hell : 0 < (6 * r + 1) * goodU de := Nat.mul_pos (by omega) hu
  have hGdef : goodG' r de h x = (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de) := rfl
  have hMt : orbitSmallMultiplicity r h x + 1 < n' / ((6 * r + 1) * goodU de) := by
    have h1 : (orbitSmallMultiplicity r h x + 2) * ((6 * r + 1) * goodU de) ≤ n' := by
      have h2 : (orbitSmallMultiplicity r h x + 2) * ((6 * r + 1) * goodU de) ≤ (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hGdef] at h3G
      omega
    exact (Nat.le_div_iff_mul_le hell).2 h1
  obtain ⟨J, B, sidx, hS⟩ := bf_seq TT r (goodU de) (orbitSmallMultiplicity r h x) hn hu hTiles hMt
  obtain ⟨F, hTT, v1, v2, v3, v4, v5, v6, v7, c1, c2, c3, c4, c5⟩ :=
    bf_frames TT r (goodU de) L₂ (goodG' r de h x) (orbitSmallMultiplicity r h x) J B sidx hr hu hLu
      (by rw [hGdef]; exact Nat.mul_le_mul_right _ (by omega)) hS
  subst hTT
  have hL2n : L₂ ≤ n' := by have := bd_U_le_G' r de h x; omega
  have hI := fun y => bd_orbit_interval F.TT L₂ (r - 1) r de h x hL2n hg y
  have hcardL := fun j => bd_letters_card F L₂ (r - 1) r de h x (by omega) hg j (c3 j)
  have hLL : L₁ ≤ L₂ := by omega
  exact ⟨F, rfl, ⟨v1, v2, v3, v4, v5, v6,
      fun j => ⟨(v7 j).1, fun x hx hc => ⟨(v7 j).2 x hx hc, bd_gap_mono F hLL (c4 j x hx hc)⟩,
        bd_gap_mono F hLL (c5 j)⟩,
      hcardL,
      fun j x _ hw => bd_oldest_far F L₁ L₂ (by omega) (by omega) hI j x
        (bd_vectors_before F (by omega) v3 v4 v5 j x hw)⟩, c3, c4, c5⟩
end Formalism.MainNotions.Pf14
