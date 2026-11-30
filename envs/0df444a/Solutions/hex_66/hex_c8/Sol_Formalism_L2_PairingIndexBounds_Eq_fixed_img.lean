-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.fixed_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:13:31.490213+00:00
-- url     : https://prove2.me/submissions/8beda95f-697b-41f5-bfa4-7037c53d0246

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Theorems.hex_c5.hex_52.Thm_Formalism_L2_Th1_H_pullOpU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hI : IsIsom H H (δ : V →ₗ[ℂ] V)) (hα : ∀ x, α (δ x) = α x) {Λ : AddSubgroup V} {F : V → ℂ}
    (hF : F ∈ fixedBy H α Λ) : pullInv δ F ∈ fixedBy H α (imgLat (δ : V →ₗ[ℂ] V) Λ) := by
  rintro _ ⟨x, hx, rfl⟩ z
  show α (δ x) * opU H (δ x) (pullInv δ F) z = pullInv δ F z
  rw [← pullOpU V H δ hI x F z, hα]
  exact hF x hx (δ.symm z)
end Formalism.L2.PairingIndexBounds.Eq
