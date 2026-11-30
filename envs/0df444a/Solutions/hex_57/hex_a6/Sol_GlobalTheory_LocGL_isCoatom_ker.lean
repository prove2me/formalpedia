-- Prove2me | solution 1 for GlobalTheory.LocGL.isCoatom_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:52:07.811211+00:00
-- url     : https://prove2.me/submissions/be2a5643-8024-451c-8e5d-85eceac3b669

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {G H M V W X : Type} [Group G] [Group H] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.LocGL
theorem _root_.solution {σ : Representation ℂ G W} {π : Representation ℂ G V} (h : σ.IsIrreducible)
    (f : π.IntertwiningMap σ) (hf : Function.Surjective f) : IsCoatom f.ker := by
  have := Model.nontrivial_of_isIrreducible h
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨fun e => hw ?_, fun S hS => ?_⟩
  · obtain ⟨v, rfl⟩ := hf w
    have : v ∈ f.ker := e ▸ trivial
    exact this
  · let T : Subrepresentation σ := ⟨S.toSubmodule.map f.toLinearMap, by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨π g v, S.apply_mem_toSubmodule g hv, f.isIntertwining _ _ g v⟩⟩
    rcases eq_bot_or_eq_top T with e | e
    · refine absurd (fun v hv => ?_) hS.not_ge
      have hx : f v ∈ T := ⟨v, hv, rfl⟩
      rw [e] at hx
      exact hx
    · refine eq_top_iff.2 fun v _ => ?_
      have hx : f v ∈ T := e ▸ trivial
      obtain ⟨x, hx, hxv⟩ := hx
      have hk : v - x ∈ f.ker := by
        show f (v - x) = 0
        rw [map_sub, sub_eq_zero]; exact hxv.symm
      have := S.toSubmodule.add_mem (hS.le hk) hx
      rwa [sub_add_cancel] at this
end GlobalTheory.LocGL
