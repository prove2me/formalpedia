-- Prove2me | solution 1 for StdGaussianProjection.map_glue
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-29T00:43:23.818647+00:00
-- url     : https://prove2.me/submissions/792a5e8d-710c-420a-a48d-42f5522c0a52

import Mathlib

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Gauss.Split
  P2M.SampQueryLB.Gauss.Glue
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Gauss.Split ====================

section

/-!
# Splitting off one coordinate of a standard Gaussian

For a unit vector `e` of a finite-dimensional Euclidean space `E` and `G ∼ N(0, I_E)`, the
coordinate `⟨e, G⟩` is `N(0, 1)` and independent of the rest `G − ⟨e, G⟩ e`. This is the one-step
form of the Gaussian conditioning lemma (Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4, p. 17).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cov_inner_stdGaussian (x y : E) :
    cov[fun u : E => ⟪x, u⟫, fun u : E => ⟪y, u⟫; stdGaussian E] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- The coordinate along a unit vector and the orthogonal remainder, as one linear map. -/
noncomputable def splitMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma splitMap_apply (e G : E) : splitMap e G = (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
  simp [splitMap, innerSL_apply_apply]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
  have hpair : HasGaussianLaw (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (splitMap e)
    simpa using h
  have hind : IndepFun (fun G : E => ⟪e, G⟫) (fun G : E => G - ⟪e, G⟫ • e) (stdGaussian E) := by
    refine hpair.indepFun_of_covariance_inner fun x y => ?_
    have h1 : (fun G : E => ⟪x, ⟪e, G⟫⟫) = fun G : E => ⟪x • e, G⟫ := by
      funext G
      rw [real_inner_smul_left]
      simp [mul_comm]
    have h2 : (fun G : E => ⟪y, G - ⟪e, G⟫ • e⟫) = fun G : E => ⟪y - ⟪y, e⟫ • e, G⟫ := by
      funext G
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hX1 : (stdGaussian E).map (fun G : E => ⟪e, G⟫) = gaussianReal 0 1 := by
    have hfun : (fun G : E => ⟪e, G⟫) = ⇑(innerSL ℝ e) := by
      funext G; rw [innerSL_apply_apply]
    have hgl : HasGaussianLaw (⇑(innerSL ℝ e)) (stdGaussian E) := by
      rw [← hfun]; exact hpair.fst
    rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [hmap, hX1]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Glue ====================

section

/-!
# Gluing two independent standard Gaussians along an orthogonal projection

For an orthogonal projection `P` of a finite-dimensional Euclidean space `E` and independent
`G', G ∼ N(0, I_E)`, the vector `P G' + (G − P G)` is again `N(0, I_E)`: under `N(0, I_E)` the
parts `P G` and `G − P G` are independent, being jointly Gaussian and uncorrelated.

This is used to supply part of the coefficients from the seed of an algorithm (Zhou, Suzuki,
arXiv:2611.05813, proofs of Lemma 5.10 and Lemma 5.11, pp. 46–47).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The two parts of a standard Gaussian along an orthogonal projection are independent. -/
theorem indepFun_proj (P : E →L[ℝ] E) (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hidem : ∀ x : E, P (P x) = P x) :
    IndepFun (fun G : E => P G) (fun G : E => G - P G) (stdGaussian E) := by
  have hpair : HasGaussianLaw (fun G : E => (P G, G - P G)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
      (P.prod (ContinuousLinearMap.id ℝ E - P))
    simpa using h
  refine hpair.indepFun_of_covariance_inner fun x y => ?_
  have h1 : (fun G : E => ⟪x, P G⟫) = fun G : E => ⟪P x, G⟫ := by
    funext G
    rw [hsa]
  have h2 : (fun G : E => ⟪y, G - P G⟫) = fun G : E => ⟪y - P y, G⟫ := by
    funext G
    rw [inner_sub_right, inner_sub_left, hsa]
  rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, ← hsa (P x) y, hidem, sub_self]

/-- **Gluing.** -/
theorem stdGaussian_glue (P : E →L[ℝ] E) (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hidem : ∀ x : E, P (P x) = P x) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      stdGaussian E := by
  have hP : Measurable fun G : E => P G := P.continuous.measurable
  have hR : Measurable fun G : E => G - P G := measurable_id.sub hP
  have hind := indepFun_proj P hsa hidem
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hR.aemeasurable).1 hind
  have hadd : Measurable fun p : E × E => p.1 + p.2 := measurable_fst.add measurable_snd
  have h1 : (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map (fun G : E => P G) (fun G : E => G - P G) := rfl
  rw [h1, ← Measure.map_map hadd (hP.prodMap hR), ← Measure.map_prod_map _ _ hP hR, ← hmap,
    Measure.map_map hadd (hP.prodMk hR)]
  have h2 : ((fun p : E × E => p.1 + p.2) ∘ fun G : E => (P G, G - P G)) = id := by
    funext G
    simp
  rw [h2, Measure.map_id]

end SampQueryLB.Dev.Gauss

end

-- ==================== the statement ====================

section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : E →L[ℝ] E)
    (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫) (hidem : ∀ x : E, P (P x) = P x) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      stdGaussian E :=
  SampQueryLB.Dev.Gauss.stdGaussian_glue P hsa hidem

end
