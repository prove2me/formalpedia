-- Prove2me | solution 1 for CVQKD.Discrete.IntervalTest.sharp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:42:16.444543+00:00
-- url     : https://prove2.me/submissions/eb777358-4e0d-4401-bbce-6450f6126052

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_b9.hex_16.Def_CVQKD_Discrete_Correction_Interval
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_fb.hex_52.Thm_CVQKD_Discrete_coldDrop_mono
import Theorems.hex_75.hex_a9.Thm_CVQKD_Discrete_coldDrop_nonneg
import Theorems.hex_95.hex_18.Thm_CVQKD_Discrete_covarianceFactor_le
import Theorems.hex_82.hex_e6.Thm_CVQKD_Discrete_jointMoment_nonneg
import Theorems.hex_86.hex_2e.Thm_CVQKD_Discrete_marginal_power_sum
import Theorems.hex_da.hex_b1.Thm_CVQKD_Discrete_slope_test
import Theorems.hex_b0.hex_12.Thm_CVQKD_Operator_truncatedDomain_subset_matrixBall

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
private theorem interval_correction {x u v : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hu : 0 < u) (hu' : u < 1) (ha : unconditionalFirstRatio Λ ≤ u)
    (hb : unconditionalSecondRatio Λ ≤ u) (hv : 0 ≤ v) (hv' : v ≤ conditionalRatio Λ) :
    covarianceFactor Λ x ≤ intervalFactor Λ x u v := by
  have hc := slope_pos hx hx' hu hu'
  refine le_trans (covarianceFactor_le hΛ hx hx' hc.le
    (slope_test hx hx' (unconditionalFirstRatio_nonneg Λ hΛ) ha hu hu')
    (slope_test hx hx' (unconditionalSecondRatio_nonneg Λ hΛ) hb hu hu')) ?_
  have h := conditionalRatio_nonneg Λ hΛ
  have h' := conditionalRatio_lt_one Λ hΛ
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx')).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have ht := (thermal_power_sum h h' (by positivity : 0 < 1+x)).nonneg
    (fun i => Real.rpow_nonneg (thermalWeight_nonneg h h' i) _)
  have hd := coldDrop_nonneg hv (hv'.trans_lt h') hx
  exact div_le_div_of_nonneg_left (mul_nonneg hm ht) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (coldDrop_mono hx hv hv' h') hc.le))
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

theorem solution {η R δ : ℝ} {G : Set ParameterMatrix}
    (hR : 0 < R) (h : IntervalTest n η R δ G) (hη : η < 1) : CovarianceTest n η R δ G := by
  intro Λ hΛ hG
  obtain ⟨x,u,v,hx,hx',hu,hu',ha,hb,hv,hv',hd⟩ := h Λ hΛ hG
  have hp := truncatedDomain_subset_matrixBall hη hΛ
  obtain ⟨hr,hr',_⟩ := geometricRatio_spec (conditionalRatio_nonneg Λ hp)
    (conditionalRatio_lt_one Λ hp) hx
  refine ⟨x,hx,hx',le_trans ?_ hd⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (jointMoment_nonneg hp hr hr' hx')
      (interval_correction hp hx hx' hu hu' ha hb hv hv') n) (Real.rpow_nonneg hR.le _)
