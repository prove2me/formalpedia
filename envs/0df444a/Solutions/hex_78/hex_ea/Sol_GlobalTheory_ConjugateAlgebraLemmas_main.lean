-- Prove2me | solution 1 for GlobalTheory.ConjugateAlgebraLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T14:42:47.166153+00:00
-- url     : https://prove2.me/submissions/b2e6ef4a-1617-47b4-84b9-19ab71f7dfaf

import Mathlib
import Definitions.hex_96.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAlgApply
import Theorems.hex_b4.hex_06.Thm_GlobalTheory_ConjugateAlgebraLemmas_aeval_conj
import Theorems.hex_69.hex_59.Thm_GlobalTheory_ConjugateAlgebraLemmas_gram_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugateAlgebraLemmas
open Matrix
namespace GlobalTheory.ConjugateAlgebraLemmas
theorem _root_.solution : ∀ {K : Type} [inst : Field K] (σ : K →+* K) {n : ℕ} (γ g : GL (Fin n) K), Matrix.transpose (Matrix.map (↑g : Matrix (Fin n) (Fin n) K) (⇑σ : K → K)) * (↑g : Matrix (Fin n) (Fin n) K) = (1 : Matrix (Fin n) (Fin n) K) → ∀ (Q : Polynomial K) {ι : Type} (u : ι → Fin n → K), LinearIndependent K u → Submodule.span K (Set.range u) = LinearMap.ker ((Matrix.toLin' : Matrix (Fin n) (Fin n) K → (Fin n → K) →ₗ[K] Fin n → K) ((Polynomial.aeval (↑(g⁻¹ * γ * g) : Matrix (Fin n) (Fin n) K) : Polynomial K → Matrix (Fin n) (Fin n) K) Q)) → (LinearIndependent K fun (i : ι) ↦ Matrix.mulVec (↑g : Matrix (Fin n) (Fin n) K) (u i)) ∧ Submodule.span K (Set.range fun (i : ι) ↦ Matrix.mulVec (↑g : Matrix (Fin n) (Fin n) K) (u i)) = LinearMap.ker ((Matrix.toLin' : Matrix (Fin n) (Fin n) K → (Fin n → K) →ₗ[K] Fin n → K) ((Polynomial.aeval (↑γ : Matrix (Fin n) (Fin n) K) : Polynomial K → Matrix (Fin n) (Fin n) K) Q)) ∧ ((Matrix.of : (ι → ι → K) → Matrix ι ι K) fun (i j : ι) ↦ ∑ k : Fin n, (σ : K → K) (Matrix.mulVec (↑g : Matrix (Fin n) (Fin n) K) (u i) k) * Matrix.mulVec (↑g : Matrix (Fin n) (Fin n) K) (u j) k) = (Matrix.of : (ι → ι → K) → Matrix ι ι K) fun (i j : ι) ↦ ∑ k : Fin n, (σ : K → K) (u i k) * u j k := by
  intro K _ σ n γ g hg Q ι u hu hspan
  have hgg : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg' : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨?_, ?_, ?_⟩
  · have hinj : Function.Injective (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)) := by
      intro x y hxy
      have h := congrArg (fun z => ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ z) hxy
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hgg'] using h
    exact hu.map' (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)) (LinearMap.ker_eq_bot.mpr hinj)
  · have hmap : Submodule.span K (Set.range fun i => (g : Matrix (Fin n) (Fin n) K) *ᵥ u i) =
        (Submodule.span K (Set.range u)).map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap, hspan, aeval_conj]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      calc Polynomial.aeval (γ : Matrix (Fin n) (Fin n) K) Q *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ x)
          = (g : Matrix (Fin n) (Fin n) K) *ᵥ ((((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
              Polynomial.aeval (γ : Matrix (Fin n) (Fin n) K) Q * (g : Matrix (Fin n) (Fin n) K)) *ᵥ x) := by
            simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
        _ = 0 := by rw [hx, Matrix.mulVec_zero]
    · intro hy
      refine ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y, ?_, ?_⟩
      · calc (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
              Polynomial.aeval (γ : Matrix (Fin n) (Fin n) K) Q * (g : Matrix (Fin n) (Fin n) K)) *ᵥ
              (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y)
            = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
              (Polynomial.aeval (γ : Matrix (Fin n) (Fin n) K) Q *ᵥ y) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hgg, Matrix.mul_one]
          _ = 0 := by rw [hy, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec]
  · ext i j
    simp only [Matrix.of_apply]
    exact gram_eq σ (g : Matrix (Fin n) (Fin n) K) hg (u i) (u j)
end GlobalTheory.ConjugateAlgebraLemmas
