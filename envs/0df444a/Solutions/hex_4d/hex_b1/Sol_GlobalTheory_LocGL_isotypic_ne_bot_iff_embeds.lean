-- Prove2me | solution 1 for GlobalTheory.LocGL.isotypic_ne_bot_iff_embeds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:30:56.447162+00:00
-- url     : https://prove2.me/submissions/ef123d7d-6794-4da6-af6b-ce4f3703d2df

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Theorems.hex_db.hex_34.Thm_GlobalTheory_LocGL_isotypic_ne_bot_iff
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
theorem _root_.solution {σ : Representation ℂ G V} {τ : Representation ℂ G W} (h : τ.IsIrreducible) :
    isotypic σ τ ≠ ⊥ ↔ Embeds τ σ := by
  rw [isotypic_ne_bot_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, (injective_iff_map_eq_zero _).2 fun w hw => ?_⟩
    rcases eq_bot_or_eq_top f.ker with e | e
    · have : w ∈ f.ker := hw
      rw [e] at this
      exact this
    · refine absurd ?_ hf
      ext x
      have : x ∈ f.ker := e ▸ trivial
      exact this
  · rintro ⟨f, hf⟩
    have := Model.nontrivial_of_isIrreducible h
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨f, fun e => hw (hf (by rw [e, map_zero]; rfl))⟩
end GlobalTheory.LocGL
