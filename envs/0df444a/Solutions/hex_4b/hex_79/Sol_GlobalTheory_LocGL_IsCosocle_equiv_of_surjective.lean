-- Prove2me | solution 1 for GlobalTheory.LocGL.IsCosocle.equiv_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:38.517432+00:00
-- url     : https://prove2.me/submissions/c2492ecd-c6d3-4bec-aae0-33d45178d1cb

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Theorems.hex_57.hex_a6.Thm_GlobalTheory_LocGL_isCoatom_ker
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace IsCosocle
theorem _root_.solution {σ : Representation ℂ G W} {τ : Representation ℂ G X} {π : Representation ℂ G V}
    (h : IsCosocle σ π) (hτ : τ.IsIrreducible) (g : π.IntertwiningMap τ) (hg : Function.Surjective g) :
    Nonempty (τ.Equiv σ) := by
  obtain ⟨-, f, hf, hS⟩ := h
  exact nonempty_equiv_of_ker_eq g hg f hf (hS _ (isCoatom_ker hτ g hg))
end IsCosocle
end GlobalTheory.LocGL
