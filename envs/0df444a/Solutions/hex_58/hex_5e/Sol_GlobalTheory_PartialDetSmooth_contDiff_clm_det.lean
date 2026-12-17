-- Prove2me | solution 1 for GlobalTheory.PartialDetSmooth.contDiff_clm_det
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:41.853692+00:00
-- url     : https://prove2.me/submissions/ebd53900-bc1f-406d-94f9-1e0d03ae32cb

import Mathlib

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ (fun f : E →L[ℝ] E => f.det) := by
  classical
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  have key : ∀ f : E →L[ℝ] E, f.det = ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      (Equiv.Perm.sign σ : ℝ) * ∏ i, c (σ i) (f (b i)) := by
    intro f
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    simp [c, LinearMap.toMatrix_apply]
  rw [show (fun f : E →L[ℝ] E => f.det) = fun f => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      (Equiv.Perm.sign σ : ℝ) * ∏ i, c (σ i) (f (b i)) from funext key]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (c (σ i)).contDiff.comp (ContinuousLinearMap.apply ℝ E (b i)).contDiff
