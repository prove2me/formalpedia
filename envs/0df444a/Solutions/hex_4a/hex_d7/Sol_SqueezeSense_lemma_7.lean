-- Prove2me | solution 1 for SqueezeSense.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:45:01.153645+00:00
-- url     : https://prove2.me/submissions/cce67909-bfab-4946-9598-37f73f24ab9d

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

/-!
# `SqueezeSense.lemma_7` — affine invariance of the multivariate Gaussian

Platform statement: if `r ∼ N[m, V]` (`V` positive semidefinite), `A` invertible and `r₀ ∈ ℝⁿ`,
then `A r + r₀ ∼ N[A m + r₀, A V Aᵀ]`.

Here `theorem solution` has *exactly* the platform type of
`prove2me_workspace/Theorems/Thm_SqueezeSense_lemma_7.lean`, and is an immediate consequence of
`affineMap_multivariateGaussian`, which is strictly stronger: **no invertibility of `A` is
needed** (the formula `map (x ↦ A x + r₀) N[m,V] = N[A m + r₀, A V Aᵀ]` holds for every matrix).

Proof of the general form: both sides are Gaussian measures on `EuclideanSpace ℝ (Fin n)`
(`IsGaussian` is stable under continuous linear maps and under translations), so
`IsGaussian.ext` reduces the statement to equality of means (`integral_id_multivariateGaussian`
plus the integral of a linear map) and of covariance bilinear forms
(`covarianceBilin_multivariateGaussian`, `covarianceBilin_map`, `covarianceBilin_map_const_add`),

`covarianceBilin (μ.map (L · + r₀)) u v = covarianceBilin μ (L† u) (L† v)`
`  = (L† u) ⬝ᵥ V *ᵥ (L† v) = ⟪L† u, toEuclideanCLM V (L† v)⟫ = ⟪u, L (V (L† v))⟫`,

and `toEuclideanCLM (A * V * Aᵀ) = L * toEuclideanCLM V * L†` with `L = toEuclideanCLM A`,
`L† = toEuclideanCLM Aᵀ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace SqueezeSense

/-- **`L7` / general form.** The pushforward of a multivariate Gaussian measure by an affine map.
No invertibility of `A` is required. -/
theorem affineMap_multivariateGaussian {n : ℕ} (m r₀ : EuclideanSpace ℝ (Fin n))
    (V A : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) :
    (multivariateGaussian m V).map (fun r => WithLp.toLp 2 (A.mulVec (WithLp.ofLp r)) + r₀) =
      multivariateGaussian (WithLp.toLp 2 (A.mulVec (WithLp.ofLp m)) + r₀)
        (A * V * A.transpose) := by
  classical
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A with hL
  change (multivariateGaussian m V).map (fun r => L r + r₀) =
    multivariateGaussian (L m + r₀) (A * V * A.transpose)
  have hS : (A * V * A.transpose).PosSemidef := by
    simpa using hV.mul_mul_conjTranspose_same A
  have hT : (Matrix.toEuclideanCLM (𝕜 := ℝ) (A * V * A.transpose) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      = L * Matrix.toEuclideanCLM (𝕜 := ℝ) V * L.adjoint := by
    rw [hL, ← ContinuousLinearMap.star_eq_adjoint]
    simp only [map_mul]
    rw [← map_star (Matrix.toEuclideanCLM (𝕜 := ℝ)) A]
    rfl
  have hG : IsGaussian ((multivariateGaussian m V).map
      (fun r : EuclideanSpace ℝ (Fin n) => L r + r₀)) := by
    rw [show (fun r : EuclideanSpace ℝ (Fin n) => L r + r₀) =
        (fun x : EuclideanSpace ℝ (Fin n) => x + r₀) ∘ L from rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    infer_instance
  refine IsGaussian.ext ?_ ?_
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq]
    rw [integral_id_multivariateGaussian,
      integral_add (ContinuousLinearMap.integrable_comp L IsGaussian.integrable_fun_id)
        (integrable_const r₀),
      ContinuousLinearMap.integral_comp_comm L IsGaussian.integrable_fun_id,
      integral_id_multivariateGaussian]
    simp
  · ext u v
    have hmap : covarianceBilin ((multivariateGaussian m V).map
        (fun r : EuclideanSpace ℝ (Fin n) => L r + r₀)) u v
        = covarianceBilin (multivariateGaussian m V) (L.adjoint u) (L.adjoint v) := by
      rw [show (fun r : EuclideanSpace ℝ (Fin n) => L r + r₀) =
          (fun x : EuclideanSpace ℝ (Fin n) => r₀ + x) ∘ L from by
        funext r; exact add_comm (L r) r₀]
      rw [← Measure.map_map (by fun_prop) (by fun_prop), covarianceBilin_map_const_add,
        covarianceBilin_map IsGaussian.memLp_two_id L u v]
    rw [hmap, covarianceBilin_multivariateGaussian hV, covarianceBilin_multivariateGaussian hS,
      ← Matrix.inner_toEuclideanCLM V (L.adjoint u) (L.adjoint v),
      ← Matrix.inner_toEuclideanCLM (A * V * A.transpose) u v,
      ContinuousLinearMap.adjoint_inner_left L
        (Matrix.toEuclideanCLM (𝕜 := ℝ) V (L.adjoint v)) u,
      hT, mul_apply_eq_comp, mul_apply_eq_comp]

/-- Lemma 7 (reduction via change of variable): if `r ∼ N[m, V]` (`V` positive semidefinite), `A`
is invertible and `r₀ ∈ ℝⁿ`, then `A r + r₀ ∼ N[A m + r₀, A V Aᵀ]`. -/
theorem lemma_7_proof {n : ℕ} (m r₀ : EuclideanSpace ℝ (Fin n)) (V A : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.PosSemidef) (hA : IsUnit A) :
    (multivariateGaussian m V).map (fun r => WithLp.toLp 2 (A.mulVec (WithLp.ofLp r)) + r₀) =
      multivariateGaussian (WithLp.toLp 2 (A.mulVec (WithLp.ofLp m)) + r₀) (A * V * A.transpose) :=
  affineMap_multivariateGaussian m r₀ V A hV

end SqueezeSense

open SqueezeSense in
/-- The platform statement of `SqueezeSense.lemma_7`. -/
theorem solution {n : ℕ} (m r₀ : EuclideanSpace ℝ (Fin n)) (V A : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.PosSemidef) (hA : IsUnit A) :
    (multivariateGaussian m V).map (fun r => WithLp.toLp 2 (A.mulVec (WithLp.ofLp r)) + r₀) =
      multivariateGaussian (WithLp.toLp 2 (A.mulVec (WithLp.ofLp m)) + r₀) (A * V * A.transpose) :=
  SqueezeSense.lemma_7_proof m r₀ V A hV hA
