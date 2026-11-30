-- Prove2me | solution 1 for GlobalTheory.Shin.IsoPart.orth_subrepresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:27.565579+00:00
-- url     : https://prove2.me/submissions/ea0fc737-c459-45da-9406-7dceb9aedba3

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Theorems.hex_bc.hex_4b.Thm_GlobalTheory_Shin_IsoPart_character_conjRep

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
theorem _root_.solution {G : Type} [Group G] [Finite G] {Y : G → ℂ} (hY : GlobalTheory.BI.IsChar ℂ ℂ Y)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (h : ∑ᶠ g, star (Y g) * LinearMap.trace ℂ V (ρ g) = 0) (A : Subrepresentation ρ) :
    ∑ᶠ g, star (Y g) * LinearMap.trace ℂ A.toSubmodule (A.toRepresentation g) = 0 := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨n, σ, hσ⟩ := hY
  have hst : ∀ g, star (Y g) = (conjRep σ).dual.character g⁻¹ := fun g => by
    rw [Representation.char_dual, inv_inv, character_conjRep, hσ]; simp
  have hne : (Nat.card G : ℂ) ≠ 0 := by
    have : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast this.ne'
  have hinv : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hne
  rw [finsum_eq_sum_of_fintype] at h ⊢
  simp only [hst] at h ⊢
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank (Representation.linHom (conjRep σ).dual ρ)
  have h2 := Representation.card_inv_mul_sum_char_eq_finrank
    (Representation.linHom (conjRep σ).dual A.toRepresentation)
  simp only [Representation.char_linHom] at h1 h2
  have h' : ∑ g : G, (conjRep σ).dual.character g⁻¹ * ρ.character g = 0 := h
  rw [h', mul_zero] at h1
  have hbot : (Representation.linHom (conjRep σ).dual ρ).invariants = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    exact_mod_cast h1.symm
  have hbot' : (Representation.linHom (conjRep σ).dual A.toRepresentation).invariants = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    have hm : A.toSubmodule.subtype ∘ₗ f ∈ (Representation.linHom (conjRep σ).dual ρ).invariants := by
      intro g
      ext1 x
      have := congrArg (fun F => ((F x : A.toSubmodule) : V)) (hf g)
      exact this
    rw [hbot, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    ext x
    exact congrArg (fun F => F x) hm
  rw [hbot', finrank_bot, Nat.cast_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by simpa using hne)
end GlobalTheory.Shin.IsoPart
