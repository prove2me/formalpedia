-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Link.arMono_reline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:14.619249+00:00
-- url     : https://prove2.me/submissions/845ae075-7d4f-4e9f-a833-05b8442c4c31

import Mathlib
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Link
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Link
theorem _root_.solution (M : RootModel Ψ N) {d₁ x₁ h₁ s₁ c₁ A₁ a₁ b₁ d₂ x₂ h₂ s₂ c₂ A₂ a₂ b₂}
    (II : IntersectionSystem) (t : ℝ) (m : Option (Ψ × Fin N) →₀ ℕ) (hx : ∀ r, x₁ t r = x₂ t r) (hA : A₁ = A₂) :
    (reline M d₁ x₁ h₁ s₁ c₁ A₁ a₁ b₁).arMono II t m = (reline M d₂ x₂ h₂ s₂ c₂ A₂ a₂ b₂).arMono II t m := by
  subst hA
  have hl : (reline M d₁ x₁ h₁ s₁ c₁ A₁ a₁ b₁).line t = (reline M d₂ x₂ h₂ s₂ c₂ A₁ a₂ b₂).line t := by
    funext o
    cases o with
    | none => rfl
    | some r => exact hx r
  unfold RootModel.arMono
  rw [hl]
  rfl
end GlobalTheory.CompanionTheory.Ar.Top.Link
