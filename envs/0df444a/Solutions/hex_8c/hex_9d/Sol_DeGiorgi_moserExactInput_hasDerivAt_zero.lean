-- Prove2me | solution 1 for DeGiorgi.moserExactInput_hasDerivAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:37.630162+00:00
-- url     : https://prove2.me/submissions/344d1048-d3b9-44bb-9354-e5acaa6ab60d

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4f.hex_60.Thm_DeGiorgi_moserExactLeftTransition_contDiff
import Theorems.hex_c7.hex_64.Thm_DeGiorgi_moserExactLeftTransition_eq_one_of_nonneg
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    HasDerivAt (moserExactInput ε N) 1 0 := by
  have hloc :
      moserExactInput ε N =ᶠ[nhds 0]
        fun t : ℝ => t * moserExactLeftTransition ε t := by
    filter_upwards [Iio_mem_nhds hN] with t ht
    have hσR : Real.smoothTransition (N + 1 - t) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have htN : t < N := ht
      linarith
    simp [moserExactInput, hσR]
  have hσL_diff : DifferentiableAt ℝ (moserExactLeftTransition ε) 0 := by
    exact ((moserExactLeftTransition_contDiff (ε := ε) hε).differentiable (by simp)).differentiableAt
  have hprod :
      HasDerivAt (fun t : ℝ => t * moserExactLeftTransition ε t)
        (1 * moserExactLeftTransition ε 0 + 0 * deriv (moserExactLeftTransition ε) 0) 0 := by
    exact (hasDerivAt_id 0).mul hσL_diff.hasDerivAt
  have hσL0 : moserExactLeftTransition ε 0 = 1 := by
    exact moserExactLeftTransition_eq_one_of_nonneg (ε := ε) hε le_rfl
  have hprod' : HasDerivAt (fun t : ℝ => t * moserExactLeftTransition ε t) 1 0 := by
    simpa [hσL0] using hprod
  exact hprod'.congr_of_eventuallyEq hloc
end DeGiorgi
