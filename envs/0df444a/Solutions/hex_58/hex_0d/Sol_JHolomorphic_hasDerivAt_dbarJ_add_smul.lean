-- Prove2me | solution 1 for JHolomorphic.hasDerivAt_dbarJ_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:42:57.091132+00:00
-- url     : https://prove2.me/submissions/40abda64-337b-4b78-97fe-5d61ca1b0f53

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add



namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

theorem hasDerivAt_dbarJ_add_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ : ℂ → E) (z : ℂ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hJ : DifferentiableAt ℝ J (u z)) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • ξ) z)
      (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) 0 := by
  have hfd : ∀ τ : ℝ, fderiv ℝ (u + τ • ξ) z = fderiv ℝ u z + τ • fderiv ℝ ξ z := by
    intro τ
    rw [fderiv_add hu (hξ.const_smul τ), fderiv_const_smul hξ τ]
  have heq : (fun τ : ℝ => dbarJ J (u + τ • ξ) z) = fun τ : ℝ =>
      (fderiv ℝ u z 1 + τ • fderiv ℝ ξ z 1) +
        J (u z + τ • ξ z) (fderiv ℝ u z Complex.I + τ • fderiv ℝ ξ z Complex.I) := by
    funext τ
    simp only [dbarJ, hfd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply]
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ u z 1 + τ • fderiv ℝ ξ z 1) (fderiv ℝ ξ z 1) 0 := by
    simpa using HasDerivAt.const_add (fderiv ℝ u z 1) (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (fderiv ℝ ξ z 1))
  have hline : HasDerivAt (fun τ : ℝ => u z + τ • ξ z) (ξ z) 0 := by
    simpa using HasDerivAt.const_add (u z) (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (ξ z))
  have hJc : HasDerivAt (fun τ : ℝ => J (u z + τ • ξ z)) (fderiv ℝ J (u z) (ξ z)) 0 := by
    have hJ' : HasFDerivAt J (fderiv ℝ J (u z)) (u z + (0 : ℝ) • ξ z) := by
      simpa using hJ.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hJ' hline
  have hv : HasDerivAt (fun τ : ℝ => fderiv ℝ u z Complex.I + τ • fderiv ℝ ξ z Complex.I)
      (fderiv ℝ ξ z Complex.I) 0 := by
    simpa using HasDerivAt.const_add (fderiv ℝ u z Complex.I)
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (fderiv ℝ ξ z Complex.I))
  have h2 := HasDerivAt.clm_apply hJc hv
  have h3 := HasDerivAt.add h1 h2
  simp only [zero_smul, add_zero] at h3
  refine h3.congr_deriv ?_
  abel

end JHolomorphic

open JHolomorphic

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ : ℂ → E) (z : ℂ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hJ : DifferentiableAt ℝ J (u z)) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • ξ) z)
      (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
        fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) 0 :=
  hasDerivAt_dbarJ_add_smul_aux J u ξ z hu hξ hJ
