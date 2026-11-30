-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.LatOf_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:59.353617+00:00
-- url     : https://prove2.me/submissions/0bf69226-ab80-4be9-96d7-7f96678a42fb

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_22.hex_02.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_eq_zero
import Theorems.hex_ac.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_mem_LatOf
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_le
import Theorems.hex_01.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_range_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (h : Res π F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (S : Submodule W (Fin n → Qq)) (h1 : S ≤ colSpan W g) (h2 : ∀ y ∈ colSpan W g, π • y ∈ S) :
    ∃ U : Submodule F (Fin n → F), LatOf (W := W) g U = S := by
  refine ⟨toF h ((S.comap (psi g)).map (red F n)), ?_⟩
  apply le_antisymm
  · intro y hy
    have hy' := LatOf_le g _ hy
    rw [← range_psi] at hy'
    obtain ⟨w, rfl⟩ := hy'
    rw [psi_mem_LatOf (W := W) g hg] at hy
    obtain ⟨w', hw', he⟩ := Submodule.mem_map.1 (show red F n w ∈ (S.comap (psi g)).map (red F n) from hy)
    have h0 : red F n (w - w') = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨w'', hw''⟩ := (red_eq_zero h _).1 h0
    have : psi g w = psi g w' + π • psi g w'' := by
      rw [← map_smul, ← hw'', ← map_add]
      congr 1
      abel
    rw [this]
    exact S.add_mem hw' (h2 _ (by rw [← range_psi]; exact LinearMap.mem_range_self _ _))
  · intro y hy
    have hy' := h1 hy
    rw [← range_psi] at hy'
    obtain ⟨w, rfl⟩ := hy'
    rw [psi_mem_LatOf (W := W) g hg]
    exact Submodule.mem_map.2 ⟨w, hy, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
