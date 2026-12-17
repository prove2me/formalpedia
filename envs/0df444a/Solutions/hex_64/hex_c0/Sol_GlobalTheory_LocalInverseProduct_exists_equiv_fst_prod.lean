-- Prove2me | solution 1 for GlobalTheory.LocalInverseProduct.exists_equiv_fst_prod
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T10:10:31.338187+00:00
-- url     : https://prove2.me/submissions/9791c5f7-0d69-49a8-a22d-93bf88e7e076

import Mathlib

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (D : E × E →L[ℝ] E)
    (h : (D.comp (ContinuousLinearMap.inr ℝ E E)).det ≠ 0) :
    ∃ L : (E × E) ≃L[ℝ] (E × E),
      (L : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod D := by
  set T := (ContinuousLinearMap.fst ℝ E E).prod D
  have hu : IsUnit ((D.comp (ContinuousLinearMap.inr ℝ E E) : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hinj' : Function.Injective (D.comp (ContinuousLinearMap.inr ℝ E E)) :=
    (Module.End.isUnit_iff _).mp hu |>.1
  have hinj : Function.Injective (T : E × E →ₗ[ℝ] E × E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hxy
    obtain ⟨rfl, hy⟩ := hxy
    have : (D.comp (ContinuousLinearMap.inr ℝ E E)) y = (D.comp (ContinuousLinearMap.inr ℝ E E)) 0 := by
      rw [map_zero]; simpa using hy
    simp [hinj' this]
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  ext p <;> rfl
