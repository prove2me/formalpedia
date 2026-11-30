-- Prove2me | solution 1 for IDPDilation.value_row_permutation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.745944+00:00
-- url     : https://prove2.me/submissions/c8d7a306-f464-489e-8b68-4e14d6b7e7d5

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

lemma vrp_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M : ℕ) (τ : Fin m ≃ Fin m) (z : Fin m → ℤ) :
    valueFn (A.submatrix τ id) f (r ∘ τ) M (z ∘ τ) = valueFn A f r M z := by
  unfold valueFn
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x => and_congr_left fun _ => ?_
  constructor
  · intro h; funext i
    have := congrFun h (τ.symm i)
    simpa [Matrix.submatrix] using this
  · intro h; funext i
    have := congrFun h (τ i)
    simpa [Matrix.submatrix] using this

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M : ℕ) (τ : Fin m ≃ Fin m) (z : Fin m → ℤ) :
    valueFn (A.submatrix τ id) f (r ∘ τ) M (z ∘ τ) = valueFn A f r M z ∧
    (∀ S : Set (Fin m → ℤ), ConvexExtensibleOnExt (valueFn A f r M) S →
      ConvexExtensibleOnExt (valueFn (A.submatrix τ id) f (r ∘ τ) M)
        ((fun w => w ∘ τ) '' S)) := by
  refine ⟨vrp_eq A f r M τ z, fun S hS => ?_⟩
  obtain ⟨F, hFc, hFeq⟩ := hS
  -- permute coordinates of the extension
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.funLeft ℝ ℝ τ.symm
  refine ⟨fun x => F (P x), ?_, ?_⟩
  · have : {q : (Fin m → ℝ) × ℝ | F (P q.1) ≤ (q.2 : EReal)} =
        (Prod.map P id) ⁻¹' {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := rfl
    rw [this]
    exact hFc.linear_preimage (LinearMap.prodMap P LinearMap.id)
  · rintro w ⟨z', hz', rfl⟩
    have hP : P (castVec (z' ∘ τ)) = castVec z' := by
      funext i; simp [P, LinearMap.funLeft, castVec]
    simp only
    rw [hP, hFeq z' hz', vrp_eq]
