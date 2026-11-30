-- Prove2me | solution 1 for GlobalTheory.Shin.IsoPart.exists_irreducible_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:44.746255+00:00
-- url     : https://prove2.me/submissions/f7f39c22-2543-4183-98a6-b6df63e696dd

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
open GlobalTheory.Shin.IsoPart
namespace GlobalTheory.Shin.IsoPart
theorem _root_.solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (C : Subrepresentation ρ) (hC : C.toSubmodule ≠ ⊥) :
    ∃ A : Subrepresentation ρ, A.toSubmodule ≠ ⊥ ∧ A.toSubmodule ≤ C.toSubmodule ∧
      A.toRepresentation.IsIrreducible := by
  have hex : ∃ d, ∃ A : Subrepresentation ρ, A.toSubmodule ≠ ⊥ ∧ A.toSubmodule ≤ C.toSubmodule ∧
      Module.finrank ℂ A.toSubmodule = d := ⟨_, C, hC, le_rfl, rfl⟩
  obtain ⟨A, hA, hAC, hd⟩ := Nat.find_spec hex
  refine ⟨A, hA, hAC, ?_⟩
  have hnt : Nontrivial A.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 hA
  have : Nontrivial (Subrepresentation A.toRepresentation) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ A.toSubmodule) (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun S => ?_⟩
  by_cases hS : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
  · right
    let B : Subrepresentation ρ := ⟨S.toSubmodule.map A.toSubmodule.subtype, by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨A.toRepresentation g v, S.apply_mem_toSubmodule g hv, rfl⟩⟩
    have hB : B.toSubmodule ≠ ⊥ := fun h => hS (by
      have h' : S.toSubmodule.map A.toSubmodule.subtype = ⊥ := h
      rw [← Submodule.comap_map_eq_of_injective A.toSubmodule.injective_subtype S.toSubmodule, h',
        Submodule.comap_bot, Submodule.ker_subtype])
    have hle := Nat.find_min' hex ⟨B, hB, (Submodule.map_subtype_le _ _).trans hAC, rfl⟩
    have hfr : Module.finrank ℂ B.toSubmodule = Module.finrank ℂ S.toSubmodule :=
      Submodule.finrank_map_subtype_eq _ _
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by omega)
end GlobalTheory.Shin.IsoPart
