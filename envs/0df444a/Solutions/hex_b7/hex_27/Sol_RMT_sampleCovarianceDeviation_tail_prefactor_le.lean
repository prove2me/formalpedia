-- Prove2me | solution 1 for RMT.sampleCovarianceDeviation_tail_prefactor_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:38.551158+00:00
-- url     : https://prove2.me/submissions/49c895da-b0e9-4736-93a2-689b8651facf

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_a9.hex_e8.Thm_RMT_seventeen_pow_le_exp_seventeen_mul
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m)
    {K t : ℝ} (hK : 0 < K) :
    2 * 17 ^ n *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) ^ 2 /
              (K ^ 4 * (m : ℝ)))
            (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) / K ^ 2)) ≤
      2 * exp (-(t ^ 2)) := by
  let q : ℝ := 4 * hdpHansonWrightConstant * (17 * (n : ℝ) + t ^ 2)
  let r : ℝ := q / (m : ℝ)
  let s : ℝ := √r
  let u : ℝ := sampleCovarianceDeviationHdpScale m n K t
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC_pos : 0 < hdpHansonWrightConstant := hdpHansonWrightConstant_pos
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    have hsum : 0 ≤ 17 * (n : ℝ) + t ^ 2 := by positivity
    positivity
  have hr_nonneg : 0 ≤ r := div_nonneg hq_nonneg hmR_pos.le
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact sqrt_nonneg r
  have hs_sq : s ^ 2 = r := by
    dsimp [s]
    exact sq_sqrt hr_nonneg
  have hu_eq : u = K ^ 2 * (s + r) := by
    dsimp [u, sampleCovarianceDeviationHdpScale, q, r, s]
  have hq_eq_mr : q = (m : ℝ) * r := by
    dsimp [r]
    field_simp [hmR_pos.ne']
  have hfirst :
      q ≤ ((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ)) := by
    have hv_nonneg : 0 ≤ s + r := add_nonneg hs_nonneg hr_nonneg
    have hs_le : s ≤ s + r := by linarith
    have hs_sq_le : s ^ 2 ≤ (s + r) ^ 2 :=
      (sq_le_sq₀ hs_nonneg hv_nonneg).mpr hs_le
    calc
      q = (m : ℝ) * r := hq_eq_mr
      _ = (m : ℝ) * s ^ 2 := by rw [hs_sq]
      _ ≤ (m : ℝ) * (s + r) ^ 2 := mul_le_mul_of_nonneg_left hs_sq_le hmR_pos.le
      _ = ((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ)) := by
        rw [hu_eq]
        field_simp [hK.ne', hmR_pos.ne']
  have hsecond :
      q ≤ ((m : ℝ) * u) / K ^ 2 := by
    calc
      q = (m : ℝ) * r := hq_eq_mr
      _ ≤ (m : ℝ) * (s + r) := by
        have : r ≤ s + r := by linarith
        exact mul_le_mul_of_nonneg_left this hmR_pos.le
      _ = ((m : ℝ) * u) / K ^ 2 := by
        rw [hu_eq]
        field_simp [hK.ne']
  have hmin : q ≤
      min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2) :=
    le_min hfirst hsecond
  have hcoef_nonpos : -(1 / (4 * hdpHansonWrightConstant)) ≤ 0 := by
    have hpos : 0 ≤ 1 / (4 * hdpHansonWrightConstant) := by positivity
    linarith
  have harg :
      -(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2) ≤
        -(17 * (n : ℝ) + t ^ 2) := by
    calc
      -(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)
          ≤ -(1 / (4 * hdpHansonWrightConstant)) * q :=
            mul_le_mul_of_nonpos_left hmin hcoef_nonpos
      _ = -(17 * (n : ℝ) + t ^ 2) := by
        dsimp [q]
        field_simp [hC_pos.ne']
  have htail_exp :
      exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) ≤
        exp (-(17 * (n : ℝ) + t ^ 2)) :=
    exp_le_exp.mpr harg
  have hcard : (17 : ℝ) ^ n ≤ exp (17 * (n : ℝ)) :=
    seventeen_pow_le_exp_seventeen_mul n
  calc
    2 * 17 ^ n *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) ^ 2 /
              (K ^ 4 * (m : ℝ)))
            (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) / K ^ 2))
        = 2 * (17 : ℝ) ^ n *
            exp (-(1 / (4 * hdpHansonWrightConstant)) *
              min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by
          simp [u]
    _ ≤ 2 * exp (17 * (n : ℝ)) * exp (-(17 * (n : ℝ) + t ^ 2)) := by
          have hleft : 2 * (17 : ℝ) ^ n ≤ 2 * exp (17 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul hleft htail_exp (le_of_lt (exp_pos _))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (le_of_lt (exp_pos _)))
    _ = 2 * exp (-(t ^ 2)) := by
          calc
            2 * exp (17 * (n : ℝ)) * exp (-(17 * (n : ℝ) + t ^ 2))
                = 2 * (exp (17 * (n : ℝ)) * exp (-(17 * (n : ℝ) + t ^ 2))) := by
                    ring
            _ = 2 * exp (17 * (n : ℝ) + (-(17 * (n : ℝ) + t ^ 2))) := by
                    rw [← exp_add]
            _ = 2 * exp (-(t ^ 2)) := by
                    congr 1
                    ring_nf
end RMT
