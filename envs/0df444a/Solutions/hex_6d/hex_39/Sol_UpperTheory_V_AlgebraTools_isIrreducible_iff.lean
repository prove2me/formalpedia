-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.isIrreducible_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:26.821034+00:00
-- url     : https://prove2.me/submissions/a73b7951-16ae-46d4-aefc-bf9d9ac54731

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution (ρ : Representation k G V) : ρ.IsIrreducible ↔ Nontrivial V ∧ IrrOn ρ ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun W hW => ?_⟩
    · by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g trivial v hv⟩ with e | e
      · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  · rintro ⟨hV, h⟩
    haveI : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule e)⟩
    refine ⟨fun W => ?_⟩
    rcases h W.toSubmodule (fun g _ v hv => W.apply_mem_toSubmodule g hv) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)
end UpperTheory.V.AlgebraTools
