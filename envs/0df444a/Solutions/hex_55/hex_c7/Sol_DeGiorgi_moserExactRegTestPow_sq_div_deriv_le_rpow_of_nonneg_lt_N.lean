-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:36.30619+00:00
-- url     : https://prove2.me/submissions/f27efd9d-18bd-4972-b682-f3c6f0eae2f9

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_1e.hex_a5.Thm_DeGiorgi_moserExactRegTestPow_zero
import Theorems.hex_88.hex_9f.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_zero
import Theorems.hex_9a.hex_ac.Thm_DeGiorgi_moserExactRegTestPow_sq_div_deriv_le_rpow
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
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
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 ≤ t) (htN : t < N) :
    (moserExactRegTestPow ε N p t) ^ 2 / deriv (moserExactRegTestPow ε N p) t ≤
      (ε + t) ^ p / (p - 1) := by
  by_cases hzero : t = 0
  · subst hzero
    have hNpos : 0 < N := by linarith
    rw [moserExactRegTestPow_zero (ε := ε) (N := N) (p := p) hε hNpos.le,
      moserExactRegTestPow_deriv_eq_zero (ε := ε) (N := N) (p := p) hε hNpos]
    have hp1 : 0 < p - 1 := by linarith
    have hrhs_nonneg : 0 ≤ ε ^ p / (p - 1) := by
      exact div_nonneg (Real.rpow_nonneg hε.le _) hp1.le
    simpa using hrhs_nonneg
  · exact moserExactRegTestPow_sq_div_deriv_le_rpow (ε := ε) (N := N) (p := p)
      hε hp (lt_of_le_of_ne ht0 (Ne.symm hzero)) htN
end DeGiorgi
