-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.Sys.five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:27.412153+00:00
-- url     : https://prove2.me/submissions/4d6c3e4e-1a58-4f47-80b4-dd17c3a59fd7

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
namespace UpperTheory.Cb.OffDiagonalContinuation
namespace Sys
theorem _root_.solution [IsFiltered J] {S₁ S₂ S₃ S₄ S₅ : Sys.{u} J} (h₁ : S₁.Hom S₂) (h₂ : S₂.Hom S₃) (h₃ : S₃.Hom S₄)
    (h₄ : S₄.Hom S₅) (c₂ : ∀ j, Function.Exact (h₁.a j) (h₂.a j)) (c₃ : ∀ j, Function.Exact (h₂.a j) (h₃.a j))
    (c₄ : ∀ j, Function.Exact (h₃.a j) (h₄.a j)) (e₂ : Function.Exact h₁.b h₂.b) (e₃ : Function.Exact h₂.b h₃.b)
    (e₄ : Function.Exact h₃.b h₄.b) (s₁ : S₁.Surj) (s₂ : S₂.Surj) (i₂ : S₂.Inj) (s₄ : S₄.Surj) (i₄ : S₄.Inj)
    (i₅ : S₅.Inj) : S₃.Surj ∧ S₃.Inj := by
  constructor
  · intro x
    obtain ⟨j, y₄, hy₄⟩ := s₄ (h₃.b x)
    have h5 : S₅.ι j (h₄.a j y₄) = 0 := by
      rw [← h₄.b_ι, hy₄]
      exact e₄.apply_apply_eq_zero x
    obtain ⟨k, f, hk⟩ := i₅ j _ h5
    rw [← h₄.a_ρ] at hk
    obtain ⟨y₃, hy₃⟩ := (c₄ k _).1 hk
    have h6 : h₃.b (x - S₃.ι k y₃) = 0 := by
      rw [map_sub, h₃.b_ι, hy₃, S₄.ι_ρ, hy₄, sub_self]
    obtain ⟨w, hw⟩ := (e₃ _).1 h6
    obtain ⟨j₂, w₂, rfl⟩ := s₂ w
    refine ⟨IsFiltered.max k j₂, S₃.ρ (IsFiltered.leftToMax k j₂) y₃ + h₂.a _ (S₂.ρ (IsFiltered.rightToMax k j₂) w₂), ?_⟩
    rw [map_add, S₃.ι_ρ, ← h₂.b_ι, S₂.ι_ρ, hw]
    abel
  · intro j y hy
    have h4 : S₄.ι j (h₃.a j y) = 0 := by rw [← h₃.b_ι, hy, map_zero]
    obtain ⟨k, f, hk⟩ := i₄ j _ h4
    rw [← h₃.a_ρ] at hk
    obtain ⟨w, hw⟩ := (c₃ k _).1 hk
    have h2 : h₂.b (S₂.ι k w) = 0 := by rw [h₂.b_ι, hw, S₃.ι_ρ, hy]
    obtain ⟨z, hz⟩ := (e₂ _).1 h2
    obtain ⟨j₁, z₁, rfl⟩ := s₁ z
    have h3 : S₂.ι (IsFiltered.max k j₁) (S₂.ρ (IsFiltered.leftToMax k j₁) w -
        h₁.a _ (S₁.ρ (IsFiltered.rightToMax k j₁) z₁)) = 0 := by
      rw [map_sub, S₂.ι_ρ, ← h₁.b_ι, S₁.ι_ρ, hz, sub_self]
    obtain ⟨m, g, hm⟩ := i₂ _ _ h3
    refine ⟨m, f ≫ IsFiltered.leftToMax k j₁ ≫ g, ?_⟩
    rw [S₃.ρ_comp, S₃.ρ_comp, ← hw, ← h₂.a_ρ, ← h₂.a_ρ]
    rw [map_sub, sub_eq_zero] at hm
    rw [hm, ← h₁.a_ρ]
    exact (c₂ m).apply_apply_eq_zero _
end Sys
end UpperTheory.Cb.OffDiagonalContinuation
