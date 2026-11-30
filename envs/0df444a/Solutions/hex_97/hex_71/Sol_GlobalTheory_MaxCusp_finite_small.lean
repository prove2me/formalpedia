-- Prove2me | solution 1 for GlobalTheory.MaxCusp.finite_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:37:40.054809+00:00
-- url     : https://prove2.me/submissions/1a5ca1b6-370a-4105-91f4-e4bf1794ae5d

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_bc.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_conj_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
open FourierCoefficientLattice
namespace GlobalTheory.MaxCusp
theorem _root_.solution {g : ℕ} (hg : 0 < g) : {y | y ∈ latZ X d g ∧ ‖y‖ < 1}.Finite := by
  set S := {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ 4}
  have hS : S.Finite := Embeddings.finite_of_norm_le E ℂ 4
  set T : Set (Matrix (Fin d) (Fin d) E) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => (fun γ => cE g * γ) '' S
  have hT : T.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => hS.image _
  refine Set.Finite.of_finite_image (f := Subtype.val) ((hT.image fun β => embH X β).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨y, ⟨⟨β, hβ, hγ, e0⟩, hn⟩, rfl⟩
  refine ⟨β, fun i _ k _ => ?_, e0.symm⟩
  obtain ⟨γ, hγi, e⟩ := hγ i k
  refine ⟨γ, ⟨hγi, fun σ => ?_⟩, e.symm⟩
  have hb2 : ∀ τ : X.Ψ, ‖τ.1 (β i k)‖ < 1 := fun τ => by
    have := (norm_le_pi_norm (y.1 τ i) k).trans
      ((norm_le_pi_norm (y.1 τ) i).trans (norm_le_pi_norm y.1 τ))
    have h2 : y.1 τ i k = τ.1 (β i k) := by rw [e0]; rfl
    rw [← h2]
    exact this.trans_lt hn
  have hτ : ∀ τ : X.Ψ, ‖τ.1 γ‖ ≤ 4 := fun τ => by
    have h := hb2 τ
    rw [e, show ((g * dEnat E : ℕ) : E) / 2 * γ = cE g * γ from rfl, map_mul, norm_mul, emb_cE,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cr_pos g hg)] at h
    nlinarith [norm_nonneg (τ.1 γ), cr_ge (E := E) g hg]
  by_cases hσ : σ ∈ X.Ψ
  · exact hτ ⟨σ, hσ⟩
  · have := hτ ⟨_, (X.conj_mem_iff σ).2 hσ⟩
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
end GlobalTheory.MaxCusp
