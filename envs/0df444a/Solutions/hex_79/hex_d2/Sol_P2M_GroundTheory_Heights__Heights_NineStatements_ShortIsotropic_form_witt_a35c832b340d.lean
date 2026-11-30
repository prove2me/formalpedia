-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_form_witt_a35c832b340d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:05:39.681192+00:00
-- url     : https://prove2.me/submissions/112d9710-6184-430c-a5a7-6ad94ef9bd43

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_d2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_isUnit_det_of_witt_3b9317c683da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution {M P : Matrix (Fin N) (Fin N) ℂ} (hW : Pᴴ * M * P = signMat N j) (x y : Fin N → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (P⁻¹ *ᵥ x) ⬝ᵥ (signMat N j *ᵥ (P⁻¹ *ᵥ y)) := by
  have hu := isUnit_det_of_witt hW
  have hx : x = P *ᵥ (P⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hy : y = P *ᵥ (P⁻¹ *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  generalize P⁻¹ *ᵥ x = a at hx ⊢
  generalize P⁻¹ *ᵥ y = b at hy ⊢
  subst hx hy
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
