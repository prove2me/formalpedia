-- Prove2me | solution 1 for GlobalTheory.CuspFactor.irr_of_atom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:12:53.983055+00:00
-- url     : https://prove2.me/submissions/48da2e64-74d9-475f-a9bc-24c81d326fe7

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CuspFactor
theorem _root_.solution (τ : Representation ℂ G V) (S : Subrepresentation τ) (hS : IsAtom S) :
    S.toRepresentation.IsIrreducible := by
  refine { toNontrivial := ⟨⟨⊥, ⊤, fun h => hS.1 ?_⟩⟩, eq_bot_or_eq_top := fun T => ?_ }
  · have h1 : (⊥ : Submodule ℂ S.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule h
    refine Subrepresentation.ext (eq_bot_iff.2 fun v hv => ?_)
    have h2 : (⟨v, hv⟩ : S.toSubmodule) ∈ (⊥ : Submodule ℂ S.toSubmodule) := by rw [h1]; trivial
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h2)
  · let T' : Subrepresentation τ := ⟨T.toSubmodule.map S.toSubmodule.subtype, by
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨_, T.apply_mem_toSubmodule g hw, rfl⟩⟩
    have hle : T' ≤ S := by
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    rcases hS.le_iff.1 hle with h | h
    · left
      refine Subrepresentation.ext (eq_bot_iff.2 fun w hw => ?_)
      have h2 : (w : V) ∈ T'.toSubmodule := ⟨w, hw, rfl⟩
      rw [h] at h2
      exact Subtype.ext h2
    · right
      refine Subrepresentation.ext (eq_top_iff.2 fun w _ => ?_)
      have h2 : (w : V) ∈ T'.toSubmodule := by rw [h]; exact w.2
      obtain ⟨w', hw', e⟩ := h2
      exact (Subtype.ext e : w' = w) ▸ hw'
end GlobalTheory.CuspFactor
