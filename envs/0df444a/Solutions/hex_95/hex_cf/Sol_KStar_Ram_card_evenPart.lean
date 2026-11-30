-- Prove2me | solution 1 for KStar.Ram.card_evenPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:58.916131+00:00
-- url     : https://prove2.me/submissions/4635062d-7116-4e9a-9764-9d26f8d48e6e

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
theorem _root_.solution (X : Subgroup (DirichletCharacter ℂ N)) :
    (∀ ψ, ψ ∈ evenPart X ↔ ψ ∈ X ∧ ψ.Even) ∧
      ((∃ ψ ∈ X, ψ.Odd) → Nat.card X = 2 * Nat.card (evenPart X)) := by
  have hmem : ∀ ψ, ψ ∈ evenPart X ↔ ψ ∈ X ∧ ψ.Even := by
    intro ψ
    rw [evenPart, Subgroup.mem_inf, mem_annihilator_iff]
    simp [DirichletCharacter.Even]
  refine ⟨hmem, ?_⟩
  rintro ⟨ψ, hψ, hodd⟩
  have hle : evenPart X ≤ X := inf_le_left
  have hidx : ((evenPart X).subgroupOf X).index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨⟨ψ, hψ⟩, fun b => ?_⟩
    have hψ' : ψ (-1) = -1 := hodd
    have e1 : b * ⟨ψ, hψ⟩ ∈ (evenPart X).subgroupOf X ↔ (b : DirichletCharacter ℂ N).Odd := by
      rw [Subgroup.mem_subgroupOf, hmem]
      simp only [SetLike.coe_mem, true_and, DirichletCharacter.Even, DirichletCharacter.Odd]
      rw [Subgroup.coe_mul, MulChar.mul_apply, hψ', mul_neg, mul_one, neg_eq_iff_eq_neg]
    have e2 : b ∈ (evenPart X).subgroupOf X ↔ (b : DirichletCharacter ℂ N).Even := by
      rw [Subgroup.mem_subgroupOf, hmem]
      simp
    rw [e1, e2]
    rcases (b : DirichletCharacter ℂ N).even_or_odd with h | h
    · exact Or.inr ⟨h, h.not_odd⟩
    · exact Or.inl ⟨h, h.not_even⟩
  rw [← Subgroup.index_mul_card ((evenPart X).subgroupOf X), hidx,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
end KStar.Ram
