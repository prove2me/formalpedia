-- Prove2me | solution 1 for JHolomorphic.deriv_dbarJ_add_smul_linear
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:43:15.010764+00:00
-- url     : https://prove2.me/submissions/7a8ae530-cfab-422f-84a1-563589153a6f

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib
import Theorems.hex_58.hex_0d.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul



namespace JHolomorphic

open Metric Filter Topology

theorem deriv_dbarJ_add_smul_linear_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  have hξ' : DifferentiableAt ℝ (a • ξ) z := hξ.const_smul a
  have hη' : DifferentiableAt ℝ (b • η) z := hη.const_smul b
  have hc : DifferentiableAt ℝ (a • ξ + b • η) z := hξ'.add hη'
  rw [(hasDerivAt_dbarJ_add_smul J u _ z hu hc hJ).deriv,
    (hasDerivAt_dbarJ_add_smul J u ξ z hu hξ hJ).deriv,
    (hasDerivAt_dbarJ_add_smul J u η z hu hη hJ).deriv]
  rw [fderiv_add hξ' hη', fderiv_const_smul hξ a, fderiv_const_smul hη b]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, smul_add]
  abel

end JHolomorphic

open JHolomorphic

open Metric Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u ξ η : ℂ → E) (z : ℂ) (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) (hJ : DifferentiableAt ℝ J (u z)) :
    deriv (fun τ : ℝ => dbarJ J (u + τ • (a • ξ + b • η)) z) 0 =
      a • deriv (fun τ : ℝ => dbarJ J (u + τ • ξ) z) 0 +
        b • deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 :=
  deriv_dbarJ_add_smul_linear_aux J u ξ η z a b hu hξ hη hJ
