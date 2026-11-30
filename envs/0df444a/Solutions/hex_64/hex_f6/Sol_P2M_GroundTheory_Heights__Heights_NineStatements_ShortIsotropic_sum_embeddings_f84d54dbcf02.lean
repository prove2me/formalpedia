-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_sum_embeddings_f84d54dbcf02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:54:36.626205+00:00
-- url     : https://prove2.me/submissions/68621851-a28b-4086-a1a4-b6506b38b441

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic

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
theorem _root_.solution (A : HermDatum Em Ψ N j) (g : (Em →+* ℂ) → ℝ) :
    ∑ σ : Em →+* ℂ, g σ = ∑ τ, (g (A.emb τ) + g ((starRingEnd ℂ).comp (A.emb τ))) := by
  let e : Ψ × Bool → (Em →+* ℂ) := fun p => if p.2 then (starRingEnd ℂ).comp (A.emb p.1) else A.emb p.1
  have cc : ∀ σ : Em →+* ℂ, (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by
    intro σ; ext x; simp
  have key : ∀ τ τ', A.emb τ ≠ (starRingEnd ℂ).comp (A.emb τ') := by
    intro τ τ' h
    refine (A.cmType (A.emb τ)).1 ⟨τ, rfl⟩ ⟨τ', ?_⟩
    rw [h, cc]
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨τ, b⟩ ⟨τ', b'⟩ h
      cases b <;> cases b' <;> simp only [e, Bool.false_eq_true, if_true, if_false] at h
      · rw [A.emb_inj h]
      · exact absurd h (key _ _)
      · exact absurd h.symm (key _ _)
      · have h' := congrArg (fun f : Em →+* ℂ => (starRingEnd ℂ).comp f) h
        simp only [cc] at h'
        rw [A.emb_inj h']
    · intro σ
      by_cases hσ : ∃ τ, A.emb τ = σ
      · obtain ⟨τ, rfl⟩ := hσ
        exact ⟨(τ, false), rfl⟩
      · obtain ⟨τ, hτ⟩ := not_not.mp (mt (A.cmType σ).2 hσ)
        refine ⟨(τ, true), ?_⟩
        simp only [e, if_true]
        rw [hτ, cc]
  rw [← he.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_bool]
  simp only [e, if_true, Bool.false_eq_true, if_false, add_comm]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
