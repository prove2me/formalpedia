-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.split_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:52.975588+00:00
-- url     : https://prove2.me/submissions/78c0a6cc-5c1f-43f1-a4e0-d486e81a886b

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (C D : Matrix (Fin n) (Fin n) k) :
    ∃ Y₀ : Matrix (Fin n) (Fin n) k, ∀ x₁ x₂ : Fin n → k, ∃ x : Fin n → k,
      x ᵥ* C = x₁ ᵥ* C ∧ x ᵥ* (D + C * Y₀) = x₂ ᵥ* (D + C * Y₀) := by
  obtain ⟨E', hE⟩ := Submodule.exists_isCompl (LinearMap.ker C.vecMulLinear)
  have hinj : LinearMap.ker (C.vecMulLinear.domRestrict E') = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro e he
    have : (e : Fin n → k) ∈ LinearMap.ker C.vecMulLinear := by
      simpa [LinearMap.mem_ker] using he
    exact Subtype.ext ((Submodule.disjoint_def.mp hE.disjoint) _ this e.2)
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let Φ : (Fin n → k) →ₗ[k] (Fin n → k) := -(D.vecMulLinear ∘ₗ E'.subtype ∘ₗ ρ)
  refine ⟨(LinearMap.toMatrix' Φ)ᵀ, ?_⟩
  set Y₀ := (LinearMap.toMatrix' Φ)ᵀ with hY₀
  have hv : ∀ c : Fin n → k, c ᵥ* Y₀ = Φ c := by
    intro c
    rw [hY₀, vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hk : ∀ e ∈ E', e ᵥ* (D + C * Y₀) = 0 := by
    intro e he
    have hρe : ρ (e ᵥ* C) = ⟨e, he⟩ := by
      have := LinearMap.congr_fun hρ ⟨e, he⟩
      simpa using this
    rw [vecMul_add, ← vecMul_vecMul, hv]
    simp [Φ, hρe]
  have hdec : ∀ x : Fin n → k, ∃ y ∈ LinearMap.ker C.vecMulLinear, ∃ z ∈ E', y + z = x := by
    intro x
    have : x ∈ LinearMap.ker C.vecMulLinear ⊔ E' := by rw [hE.sup_eq_top]; trivial
    exact Submodule.mem_sup.mp this
  intro x₁ x₂
  obtain ⟨e₁, he₁, f₁, hf₁, rfl⟩ := hdec x₁
  obtain ⟨e₂, he₂, f₂, hf₂, rfl⟩ := hdec x₂
  have hc₁ : e₁ ᵥ* C = 0 := by simpa [LinearMap.mem_ker] using he₁
  have hc₂ : e₂ ᵥ* C = 0 := by simpa [LinearMap.mem_ker] using he₂
  refine ⟨f₁ + e₂, ?_, ?_⟩
  · rw [add_vecMul, add_vecMul, hc₁, hc₂]; simp
  · rw [add_vecMul, add_vecMul, hk _ hf₁, hk _ hf₂]; simp
end GlobalTheory.CompanionTheory.Jp.Pos
