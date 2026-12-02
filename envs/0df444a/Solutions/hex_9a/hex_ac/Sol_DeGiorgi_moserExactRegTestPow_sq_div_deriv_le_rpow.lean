-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:29.256871+00:00
-- url     : https://prove2.me/submissions/653f5a65-4b50-43ed-8602-417581eced08

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_00.hex_c4.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_shifted
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_0c.hex_f7.Thm_DeGiorgi_moserExactRegTestPow_eq_shifted_of_nonneg_le_N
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
    (ht0 : 0 < t) (htN : t < N) :
    (moserExactRegTestPow ε N p t) ^ 2 / deriv (moserExactRegTestPow ε N p) t ≤
      (ε + t) ^ p / (p - 1) := by
  rw [moserExactRegTestPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε ht0.le htN.le,
    moserExactRegTestPow_deriv_eq_shifted (ε := ε) (N := N) (p := p) hε ht0 htN]
  have hden_pos : 0 < (p - 1) * (ε + t) ^ (p - 2) := by
    have hp1 : 0 < p - 1 := by linarith
    exact mul_pos hp1 (Real.rpow_pos_of_pos (by linarith) _)
  have hnum_le : ((ε + t) ^ (p - 1) - ε ^ (p - 1)) ^ 2 ≤ ((ε + t) ^ (p - 1)) ^ 2 := by
    have hA_nonneg : 0 ≤ (ε + t) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have hB_nonneg : 0 ≤ ε ^ (p - 1) := Real.rpow_nonneg hε.le _
    have hnn : 0 ≤ (ε + t) ^ (p - 1) - ε ^ (p - 1) := by
      refine sub_nonneg.mpr ?_
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hsub_le : (ε + t) ^ (p - 1) - ε ^ (p - 1) ≤ (ε + t) ^ (p - 1) := by
      linarith
    nlinarith [hnn, hsub_le]
  have hbase_pos : 0 < ε + t := by linarith
  have hpow :
      ((ε + t) ^ (p - 1)) ^ 2 / ((p - 1) * (ε + t) ^ (p - 2)) = (ε + t) ^ p / (p - 1) := by
    have hpow_num :
        ((ε + t) ^ (p - 1)) ^ 2 = (ε + t) ^ p * (ε + t) ^ (p - 2) := by
      rw [← Real.rpow_natCast ((ε + t) ^ (p - 1)) 2, ← Real.rpow_mul hbase_pos.le,
        ← Real.rpow_add hbase_pos]
      congr 1
      ring
    have hp1_ne : p - 1 ≠ 0 := by linarith
    have hbasepow_ne : (ε + t) ^ (p - 2) ≠ 0 := by
      exact (Real.rpow_pos_of_pos hbase_pos _).ne'
    rw [hpow_num]
    field_simp [hden_pos.ne', hp1_ne, hbasepow_ne]
  have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
  simpa [hpow] using hdiv
end DeGiorgi
