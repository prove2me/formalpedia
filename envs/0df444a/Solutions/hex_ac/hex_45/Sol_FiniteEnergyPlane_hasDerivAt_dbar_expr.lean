-- Prove2me | solution 1 for FiniteEnergyPlane.hasDerivAt_dbar_expr
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T18:12:36.141655+00:00
-- url     : https://prove2.me/submissions/bb5087aa-32a9-4a79-b30b-1ea09c012639

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Derivative at `0` of `τ ↦ L τ 1 + J (B τ) (L τ i)`. -/
theorem hasDerivAt_dbar_expr_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] X) {L : ℝ → ℂ →L[ℝ] X} {B : ℝ → X} {L' : ℂ →L[ℝ] X} {B' : X}
    (hL : HasDerivAt L L' 0) (hB : HasDerivAt B B' 0) (hJ : DifferentiableAt ℝ J (B 0)) :
    HasDerivAt (fun τ => L τ 1 + J (B τ) (L τ Complex.I))
      (L' 1 + fderiv ℝ J (B 0) B' (L 0 Complex.I) + J (B 0) (L' Complex.I)) 0 := by
  have h1 := hL.clm_apply (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  have hJB : HasDerivAt (fun τ => J (B τ)) (fderiv ℝ J (B 0) B') 0 :=
    hJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB
  have h2 := hJB.clm_apply (hL.clm_apply (hasDerivAt_const (0 : ℝ) Complex.I))
  refine (h1.add h2).congr_deriv ?_
  simp only [map_zero, add_zero]
  abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] X) {L : ℝ → ℂ →L[ℝ] X} {B : ℝ → X} {L' : ℂ →L[ℝ] X} {B' : X}
    (hL : HasDerivAt L L' 0) (hB : HasDerivAt B B' 0) (hJ : DifferentiableAt ℝ J (B 0)) :
    HasDerivAt (fun τ => L τ 1 + J (B τ) (L τ Complex.I))
      (L' 1 + fderiv ℝ J (B 0) B' (L 0 Complex.I) + J (B 0) (L' Complex.I)) 0 :=
  hasDerivAt_dbar_expr_aux J hL hB hJ
