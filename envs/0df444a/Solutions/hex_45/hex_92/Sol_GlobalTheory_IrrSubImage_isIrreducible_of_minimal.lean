-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.isIrreducible_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:32.062477+00:00
-- url     : https://prove2.me/submissions/4d610d56-f131-4625-b8f6-c7281af64af4

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution {η : Representation k H Y} (R : Subrepresentation η)
    (hne : R.toSubmodule ≠ ⊥)
    (h : ∀ U : Subrepresentation η, U.toSubmodule ≤ R.toSubmodule →
      U.toSubmodule = ⊥ ∨ R.toSubmodule ≤ U.toSubmodule) :
    R.toRepresentation.IsIrreducible := by
  refine { toNontrivial := ?_, eq_bot_or_eq_top := ?_ }
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨⊥, ⊤, fun he => hy0 ?_⟩
    have h1 : (⟨y, hy⟩ : R.toSubmodule) ∈ (⊤ : Subrepresentation R.toRepresentation).toSubmodule :=
      Submodule.mem_top
    rw [← he] at h1
    have h2 := (Submodule.mem_bot k).1 h1
    simpa using congrArg Subtype.val h2
  · intro U'
    let U : Subrepresentation η := ⟨U'.toSubmodule.map R.toSubmodule.subtype, by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨R.toRepresentation g v, U'.apply_mem_toSubmodule g hv, rfl⟩⟩
    rcases h U (by rintro _ ⟨v, -, rfl⟩; exact v.2) with h1 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      show U'.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro v hv
      have h3 : (v : Y) ∈ U.toSubmodule := ⟨v, hv, rfl⟩
      rw [h1] at h3
      exact (Submodule.mem_bot k).2 (Subtype.ext ((Submodule.mem_bot k).1 h3))
    · right
      apply Subrepresentation.toSubmodule_injective
      show U'.toSubmodule = ⊤
      rw [eq_top_iff]
      intro v _
      obtain ⟨w, hw, hwv⟩ := h1 v.2
      have h4 : w = v := Subtype.ext hwv
      subst h4
      exact hw
end GlobalTheory.IrrSubImage
