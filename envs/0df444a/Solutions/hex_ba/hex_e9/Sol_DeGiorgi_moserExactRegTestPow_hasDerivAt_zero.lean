-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_hasDerivAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:27.010384+00:00
-- url     : https://prove2.me/submissions/112ccf11-5123-4626-aefc-54c1436c7f5c

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_8c.hex_9d.Thm_DeGiorgi_moserExactInput_hasDerivAt_zero
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_10.hex_be.Thm_DeGiorgi_moserExactInput_eq_self_of_nonneg_le_N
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
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    HasDerivAt (moserExactRegTestPow ε N p)
      ((p - 1) * ε ^ (p - 2)) 0 := by
  have hinput :
      HasDerivAt (moserExactInput ε N) 1 0 :=
    moserExactInput_hasDerivAt_zero (ε := ε) (N := N) hε hN
  have hbase :
      HasDerivAt (fun t : ℝ => (ε + moserExactInput ε N t) ^ (p - 1))
        (((p - 1) * (ε + moserExactInput ε N 0) ^ ((p - 1) - 1)) * 1) 0 := by
    simpa using
      ((hinput.const_add ε).rpow_const
        (p := p - 1) (Or.inl (by
          have hε0 : 0 < ε + moserExactInput ε N 0 := by
            rw [moserExactInput_eq_self_of_nonneg_le_N (ε := ε) hε le_rfl hN.le]
            linarith
          linarith)))
  have hinput0 : moserExactInput ε N 0 = 0 := by
    rw [moserExactInput_eq_self_of_nonneg_le_N (ε := ε) hε le_rfl hN.le]
  have hbase' :
      HasDerivAt (fun t : ℝ => (ε + moserExactInput ε N t) ^ (p - 1))
        ((p - 1) * ε ^ (p - 2)) 0 := by
    have hpow : (p - 1) - 1 = p - 2 := by ring
    simpa [hinput0, hpow] using hbase
  change HasDerivAt
    (fun t : ℝ => (ε + moserExactInput ε N t) ^ (p - 1) - ε ^ (p - 1))
    ((p - 1) * ε ^ (p - 2)) 0
  exact hbase'.sub_const (ε ^ (p - 1))
end DeGiorgi
