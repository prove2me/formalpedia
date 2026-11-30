-- Prove2me | solution 1 for MathlibGap.multivariateGaussian_submodule_null
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:03.169131+00:00
-- url     : https://prove2.me/submissions/335fd3ee-748e-45eb-988d-e2f0473a0839

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution {l : ℕ} (T : Matrix (Fin l) (Fin l) ℝ) (hT : T.PosDef)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hV : V ≠ ⊤) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T (V : Set _) = 0 := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ Vᗮ, a ≠ 0 := by
    by_contra h
    push Not at h
    exact hV (Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr h))
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin l)) := innerSL ℝ a
  have hsub : (V : Set _) ⊆ L ⁻¹' {0} := fun x hx => by
    simpa [L] using Submodule.inner_left_of_mem_orthogonal hx ha
  have hvar : Var[L; μ] = a.ofLp ⬝ᵥ Matrix.mulVec T a.ofLp := by
    have hL : (⇑L) = fun u => inner ℝ a u := rfl
    rw [hL, ← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hT.posSemidef]
  have hpos : 0 < a.ofLp ⬝ᵥ Matrix.mulVec T a.ofLp := by
    have := hT.dotProduct_mulVec_pos (x := a.ofLp) (by simpa using ha0)
    simpa using this
  have hne : (Var[L; μ]).toNNReal ≠ 0 := by
    rw [hvar]; simpa using hpos
  have := nullSingletonClass_gaussianReal (μ := μ[L]) hne
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0),
    IsGaussian.map_eq_gaussianReal L]
  exact measure_singleton 0
