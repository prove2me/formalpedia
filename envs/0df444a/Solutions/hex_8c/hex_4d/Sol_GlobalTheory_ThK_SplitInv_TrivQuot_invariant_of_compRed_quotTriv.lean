-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:40.17022+00:00
-- url     : https://prove2.me/submissions/2dcc3df3-88ca-4982-aeeb-f5f0a93ea03a

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Theorems.hex_a5.hex_8b.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_sup
import Theorems.hex_34.hex_2e.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_inf
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_span_orbit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_ThK_SplitInv_rt_one
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
namespace GlobalTheory.ThK.SplitInv.TrivQuot
theorem _root_.solution :
    ∀ (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)), RStable G₀ S → CompRed G₀ S → QuotTriv G₀ S →
      ∀ φ ∈ S, ∀ k ∈ G₀, ∀ g, φ (g * k) = φ g := by
  intro H _ G₀ S hS hCR hQT x hx k hk
  suffices h : rt k x = x from fun g => congrFun h g
  by_contra hne
  set a₀ : H → ℂ := rt k x - x with ha₀
  have ha₀S : a₀ ∈ S := S.sub_mem (hS x hx k hk) hx
  set C : Submodule ℂ (H → ℂ) := Submodule.span ℂ {ψ | ∃ g ∈ G₀, ψ = rt g a₀} with hCdef
  have hCst : RStable G₀ C := rStable_span_orbit G₀ a₀
  have ha₀C : a₀ ∈ C := Submodule.subset_span ⟨1, G₀.one_mem, (rt_one a₀).symm⟩
  have hCS : C ≤ S := by
    rw [hCdef, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hS a₀ ha₀S g hg
  obtain ⟨C', hC'S, hC'st, hCC'inf, hCC'sup⟩ := hCR C hCS hCst
  let P : Set (Submodule ℂ (H → ℂ)) := {M | M ≤ C ∧ RStable G₀ M ∧ a₀ ∉ M}
  have hbot : (⊥ : Submodule ℂ (H → ℂ)) ∈ P := by
    refine ⟨bot_le, fun φ hφ k _ => ?_, ?_⟩
    · rw [Submodule.mem_bot] at hφ ⊢; subst hφ; rfl
    · rw [Submodule.mem_bot]; intro h0; apply hne; rw [← sub_eq_zero]; exact h0
  obtain ⟨M, -, hMmax⟩ := zorn_le_nonempty₀ P (fun c hcP hch y hy => by
    have hne' : c.Nonempty := ⟨y, hy⟩
    have hdir := hch.directedOn
    refine ⟨sSup c, ⟨sSup_le fun z hz => (hcP hz).1, fun φ hφ k hk => ?_, fun ha => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨z, hz, hφz⟩ := (Submodule.mem_sSup_of_directed hne' hdir).1 hφ
      exact le_sSup hz ((hcP hz).2.1 φ hφz k hk)
    · obtain ⟨z, hz, haz⟩ := (Submodule.mem_sSup_of_directed hne' hdir).1 ha
      exact (hcP hz).2.2 haz) ⊥ hbot
  obtain ⟨⟨hMC, hMst, ha₀M⟩, hMle⟩ := hMmax
  set N := M ⊔ C' with hN
  have hNst : RStable G₀ N := rStable_sup hMst hC'st
  have hNS : N ≤ S := sup_le (hMC.trans hCS) hC'S
  have hNC : N ⊓ C = M := by
    rw [hN, sup_inf_assoc_of_le C' hMC, inf_comm, hCC'inf, sup_bot_eq]
  have ha₀N : a₀ ∉ N := fun h => ha₀M (hNC ▸ ⟨h, ha₀C⟩)
  have hNneS : N ≠ S := fun h => ha₀N (h ▸ ha₀S)
  have hmaxN : ∀ N' : Submodule ℂ (H → ℂ), RStable G₀ N' → N ≤ N' → N' ≤ S → N' = N ∨ N' = S := by
    intro N' hN'st hNN' hN'S
    by_cases ha : a₀ ∈ N'
    · right
      refine le_antisymm hN'S ?_
      have hCN' : C ≤ N' := by
        rw [hCdef, Submodule.span_le]
        rintro _ ⟨g, hg, rfl⟩
        exact hN'st a₀ ha g hg
      rw [← hCC'sup]
      exact sup_le hCN' ((le_sup_right : C' ≤ N).trans hNN')
    · left
      have hC'N' : C' ≤ N' := (le_sup_right : C' ≤ N).trans hNN'
      have hMN' : M ≤ N' ⊓ C := le_inf ((le_sup_left : M ≤ N).trans hNN') hMC
      have hP : N' ⊓ C ∈ P := ⟨inf_le_right, rStable_inf hN'st hCst, fun h => ha h.1⟩
      have hle : N' ⊓ C ≤ M := hMle hP hMN'
      refine le_antisymm ?_ hNN'
      have e : N' = C' ⊔ C ⊓ N' := by
        rw [← sup_inf_assoc_of_le C hC'N', sup_comm, hCC'sup]
        exact (inf_eq_right.2 hN'S).symm
      rw [e, hN, sup_comm M C']
      exact sup_le_sup_left (by rw [inf_comm]; exact hle) C'
  exact ha₀N (hQT N hNS hNst hNneS hmaxN x hx k hk)
end GlobalTheory.ThK.SplitInv.TrivQuot
