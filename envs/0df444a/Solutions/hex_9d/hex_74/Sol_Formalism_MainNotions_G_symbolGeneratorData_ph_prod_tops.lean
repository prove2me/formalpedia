-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_prod_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:10.772355+00:00
-- url     : https://prove2.me/submissions/311029d8-bc38-40fb-9be2-0c9b82cf5370

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Theorems.hex_ae.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_z_mono
import Theorems.hex_bc.hex_56.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_mem_nonW
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_add_mul_alt
import Theorems.hex_4e.hex_a9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_natCast_self
import Theorems.hex_b0.hex_ce.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_position_injective_window
import Theorems.hex_da.hex_6a.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {M : Type*} [CommMonoid M] (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (f : Fin n' → M) :
    ∏ j ∈ Finset.range F.J, ∏ x ∈ nonW F (j : ℤ), f (posOf n' x) = ∏ s ∈ F.TT, f s := by
  have hper : F.fr ((F.J : ℤ) - 1) (r - 1) = F.fr (-1) (r - 1) + n' := by
    have := hV.2.1 (-1) (r - 1)
    rw [← this]; congr 1
  have hwin : ∀ j ∈ Finset.range F.J, ∀ x ∈ nonW F (j : ℤ),
      F.fr (-1) (r - 1) + 1 ≤ x ∧ x < F.fr (-1) (r - 1) + 1 + n' := by
    intro j hj x hx
    rw [ph_mem_nonW F hV hr] at hx
    have hj' := Finset.mem_range.1 hj
    have a1 := ph_z_mono F hV hr (j := -1) (j' := (j : ℤ) - 1) (by omega)
    have a2 := ph_z_mono F hV hr (j := (j : ℤ)) (j' := (F.J : ℤ) - 1) (by omega)
    omega
  rw [← Finset.prod_biUnion]
  · apply Finset.prod_bij (fun x _ => posOf n' x)
    · intro x hx
      obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.1 hx
      exact ((ph_mem_nonW F hV hr _ _).1 hx).2.2
    · intro x hx y hy h
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨j', hj', hy⟩ := Finset.mem_biUnion.1 hy
      exact residue_position_injective_window n' _ x y (hwin j hj x hx) (hwin j' hj' y hy) h
    · intro s hs
      set c : ℤ := F.fr (-1) (r - 1) + 1 with hc
      have hn0 : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
      have b1 := Int.emod_nonneg ((s.val : ℤ) - c) hn0.ne'
      have b2 := Int.emod_lt_of_pos ((s.val : ℤ) - c) hn0
      have b3 := Int.emod_def ((s.val : ℤ) - c) n'
      have hx0 : c + ((s.val : ℤ) - c) % n' = (s.val : ℤ) + n' * (-(((s.val : ℤ) - c) / n')) := by
        rw [b3]; ring
      have hp : posOf n' (c + ((s.val : ℤ) - c) % n') = s := by
        rw [hx0, posOf_add_mul_alt, posOf_natCast_self]
      obtain ⟨j, h1, h2⟩ := mn_cover F L₁ N₁ hV hr (c + ((s.val : ℤ) - c) % n') (by rw [hp]; exact hs)
      have h3 : c + ((s.val : ℤ) - c) % n' ∈ nonW F j := by
        unfold nonW; rw [Finset.mem_filter]; exact ⟨h1, h2⟩
      have h4 := (ph_mem_nonW F hV hr _ _).1 h3
      have j0 : 0 ≤ j := by
        by_contra h
        have := ph_z_mono F hV hr (j := j) (j' := -1) (by omega)
        omega
      have j1 : j < F.J := by
        by_contra h
        have := ph_z_mono F hV hr (j := (F.J : ℤ) - 1) (j' := j - 1) (by omega)
        omega
      refine ⟨_, Finset.mem_biUnion.2 ⟨j.toNat, Finset.mem_range.2 (by omega), ?_⟩, hp⟩
      rw [Int.toNat_of_nonneg j0]; exact h3
    · intro x _; rfl
  · intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    rw [ph_mem_nonW F hV hr] at hx hy
    rcases lt_or_gt_of_ne hne with h | h
    · have := ph_z_mono F hV hr (j := (j : ℤ)) (j' := (j' : ℤ) - 1) (by omega)
      omega
    · have := ph_z_mono F hV hr (j := (j' : ℤ)) (j' := (j : ℤ) - 1) (by omega)
      omega
end Formalism.MainNotions.G.symbolGeneratorData
