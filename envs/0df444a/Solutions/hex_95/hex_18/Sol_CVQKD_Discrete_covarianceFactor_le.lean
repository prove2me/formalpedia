-- Prove2me | solution 1 for CVQKD.Discrete.covarianceFactor_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:11.230346+00:00
-- url     : https://prove2.me/submissions/d8362e6d-c993-489e-809f-aa6dec006a68

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_4d.hex_f8.Thm_CVQKD_Discrete_coldDrop_eq
import Theorems.hex_75.hex_a9.Thm_CVQKD_Discrete_coldDrop_nonneg
import Theorems.hex_86.hex_2e.Thm_CVQKD_Discrete_marginal_power_sum
import Theorems.hex_c3.hex_48.Thm_CVQKD_Discrete_residual_lower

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

private theorem power_balance {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x)
    (c : ℝ) :
    let r := geometricRatio t x
    r+(1-r)*(1/(1-t)+c*t/(1-t)^2) =
      (1-t^(1+x))/(1-t) * (1+c*coldDrop t x) := by
  intro r
  have hp := sub_pos.mpr ht'
  have hg : 0 < 1-t*r := by
    unfold r
    rw [← conditional_product ht hx]
    exact sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity))
  rw [coldDrop_eq ht ht' hx,conditional_product ht hx]
  change _ = (1-t*r)/(1-t) * (1+c*(t*(1-r)/((1-t)*(1-t*r))))
  have hh : (1-t*r)/(1-t) * (c*(t*(1-r)/((1-t)*(1-t*r)))) =
      c*t*(1-r)/(1-t)^2 := by
    field_simp
  conv_rhs => rw [mul_add, hh]
  field_simp
  ring

private theorem factor_balance {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x)
    (P c : ℝ) (hc : 0 ≤ c) :
    let r := geometricRatio t x
    (1-t)^x * P / (r+(1-r)*(1/(1-t)+c*t/(1-t)^2)) =
      P * thermalPower t (1+x) / (1+c*coldDrop t x) := by
  have hp := sub_pos.mpr ht'
  have hg := sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity : 0 < 1+x))
  have hs := coldDrop_nonneg ht ht' hx
  have hz : 0 < 1+c*coldDrop t x := by positivity
  intro r
  unfold r
  rw [power_balance ht ht' hx,thermalPower,Real.rpow_add hp,Real.rpow_one]
  field_simp

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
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
include hΛ

theorem solution {c x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c)
    (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) :
    covarianceFactor Λ x ≤ correctedProduct Λ x c := by
  have ha := conditionalRatio_nonneg Λ hΛ
  have ha' := conditionalRatio_lt_one Λ hΛ
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx')).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have ht := sub_pos.mpr ha'
  obtain ⟨hr,hr',_⟩ := geometricRatio_spec ha ha' hx
  have hu := sub_nonneg.mpr hr'
  unfold covarianceFactor jointMoment correctedProduct
  rw [← factor_balance ha ha' hx _ _ hc]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (residual_lower hΛ hx hx' hc hca hcb) hu)
