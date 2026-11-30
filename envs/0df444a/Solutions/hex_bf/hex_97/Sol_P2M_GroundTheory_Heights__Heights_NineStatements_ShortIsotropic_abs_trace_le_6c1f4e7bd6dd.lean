-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trace_le_6c1f4e7bd6dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:43.106061+00:00
-- url     : https://prove2.me/submissions/d8961c74-45da-4553-aabc-bea03a5e8925

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_64.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02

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
theorem _root_.solution (A : HermDatum Em Ψ N j) (x : Em) :
    |((Algebra.trace ℚ Em x : ℚ) : ℝ)| ≤ ∑ τ, 2 * ‖A.emb τ x‖ := by
  have htr : ((Algebra.trace ℚ Em x : ℚ) : ℂ) = ∑ σ : Em →+* ℂ, σ x := by
    have h := trace_eq_sum_embeddings (K := ℚ) (L := Em) (E := ℂ) (x := x)
    rw [eq_ratCast (algebraMap ℚ ℂ)] at h
    rw [h]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom Em ℂ) _ _ (fun _ => rfl)).symm
  have habs : |((Algebra.trace ℚ Em x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ Em x : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [habs, htr]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [sum_embeddings A (fun σ => ‖σ x‖)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [two_mul]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
