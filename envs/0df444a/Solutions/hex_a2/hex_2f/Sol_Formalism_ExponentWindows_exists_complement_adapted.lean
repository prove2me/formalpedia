-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_complement_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:36.755214+00:00
-- url     : https://prove2.me/submissions/62ed215e-d4d8-43a4-998e-dc4642f3f3f9

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Theorems.hex_bd.hex_10.Thm_Formalism_ExponentWindows_exists_isCompl_of_saturated
import Theorems.hex_44.hex_8f.Thm_Formalism_ExponentWindows_le_saturation
import Theorems.hex_8b.hex_b0.Thm_Formalism_ExponentWindows_saturation_saturated
import Theorems.hex_46.hex_78.Thm_Formalism_ExponentWindows_finrank_saturation_le
import Theorems.hex_8d.hex_9f.Thm_Formalism_ExponentWindows_finrank_sup_add_finrank_inf
import Theorems.hex_40.hex_2d.Thm_Formalism_ExponentWindows_finrank_iInf_ge
import Theorems.hex_4b.hex_1e.Thm_Formalism_ExponentWindows_finrank_sup_iSup_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Module
namespace Formalism.ExponentWindows
theorem _root_.solution : UnivPart := by
  intro O _ _ _ ϖ hϖ r m Up Dn C F hCs hFs hCr hFr
  set W : Submodule O (Fin r → O) := ⨅ s ∈ Up, C s with hWdef
  have hWmem : ∀ v, v ∈ W ↔ ∀ s ∈ Up, v ∈ C s := by
    intro v; simp [W, Submodule.mem_iInf]
  have hWsat : ∀ v : Fin r → O, ϖ • v ∈ W → v ∈ W := by
    intro v hv
    rw [hWmem] at hv ⊢
    exact fun s hs => hCs s hs v (hv s hs)
  obtain ⟨L₂, hL₂⟩ := exists_isCompl_of_saturated hϖ W hWsat
  set T : Submodule O (Fin r → O) := L₂ ⊔ ⨆ s ∈ Dn, F s
  set Lrest := saturation ϖ T
  set X := W ⊓ Lrest
  have hXsat : ∀ v : Fin r → O, ϖ • v ∈ X → v ∈ X := by
    intro v hv
    exact ⟨hWsat v hv.1, saturation_saturated T v hv.2⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl_of_saturated hϖ X hXsat
  refine ⟨W ⊓ Q, Lrest, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      exact (Submodule.disjoint_def.mp hQ.disjoint) v ⟨hv1.1, hv2⟩ hv1.2
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v ∈ W ⊔ L₂ := by rw [hL₂.sup_eq_top]; trivial
      obtain ⟨w, hw, l, hl, rfl⟩ := Submodule.mem_sup.mp hv
      have hw' : w ∈ X ⊔ Q := by rw [hQ.sup_eq_top]; trivial
      obtain ⟨x, hx, q, hq, hxq⟩ := Submodule.mem_sup.mp hw'
      have hqW : q ∈ W := by
        have : q = w - x := by rw [← hxq]; abel
        rw [this]; exact W.sub_mem hw hx.1
      have hlL : l ∈ Lrest := le_saturation T (Submodule.mem_sup_left hl)
      rw [← hxq]
      exact Submodule.mem_sup.mpr ⟨q, Submodule.mem_inf.mpr ⟨hqW, hq⟩, x + l,
        Lrest.add_mem hx.2 hlL, by abel⟩
  · intro s hs v hv
    exact (hWmem v).mp hv.1 s hs
  · intro s hs
    refine le_trans ?_ (le_saturation T)
    refine le_trans ?_ le_sup_right
    exact le_trans (le_iSup₂_of_le s hs le_rfl) le_rfl
  · have h1 : finrank O Lrest ≤ finrank O T := finrank_saturation_le hϖ T
    have h2 : finrank O T ≤ finrank O L₂ + m * Dn.card := finrank_sup_iSup_le m L₂ F Dn hFr
    have h3 : r ≤ finrank O W + m * Up.card := finrank_iInf_ge m C Up hCr
    have h4 := finrank_sup_add_finrank_inf W L₂
    rw [hL₂.sup_eq_top, hL₂.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun] at h4
    rw [Nat.mul_add]
    omega
end Formalism.ExponentWindows
