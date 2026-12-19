-- Prove2me | solution 1 for CVQKD.Discrete.window_row
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:34:57.141096+00:00
-- url     : https://prove2.me/submissions/d45faab7-25c9-4a89-b302-946801976930

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c9.hex_ab.Thm_CVQKD_Discrete_geometric_parseval
import Theorems.hex_83.hex_cd.Thm_CVQKD_Discrete_shadow_coefficient
import Theorems.hex_a3.hex_a2.Thm_CVQKD_Discrete_slice_kernel

noncomputable section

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) (k : ℕ × ℕ) :
    ENNReal.ofReal (gaussianDensity 1 (bobVariance Λ) y) *
      (∑' j, ENNReal.ofReal (oneCost Λ x y k j)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (windowCoeff Λ x r *
        testWindow r (conditionalDisplacement Λ y) z * weightedKernel Λ x z y k) := by
  let p := unconditionalWeight Λ k
  let c := (1-conditionalRatio Λ)^x / r * p^(-x) / p
  let u := honestSlice Λ y k
  let m := conditionalDisplacement Λ y
  have hp := unconditionalWeight_nonneg Λ hΛ k
  have ha := conditionalRatio_nonneg Λ hΛ
  have hb := conditionalRatio_lt_one Λ hΛ
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hb.le) _) hr.le)
      (Real.rpow_nonneg hp _)) hp
  have hg := gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have hw : (∑' j, ENNReal.ofReal (oneCost Λ x y k j)) ≤ ENNReal.ofReal c *
      ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2) := by
    rw [← geometric_parseval hr hr',← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [← ENNReal.ofReal_mul hc,oneCost,columnMoment,slice_conditional]
    exact ENNReal.ofReal_le_ofReal (shadow_coefficient hr ha hb hp ht j _)
  refine le_trans (mul_le_mul' le_rfl hw) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hg.le]
  exact le_of_eq (congrArg ENNReal.ofReal (slice_kernel (r := r) hΛ hx y z k))
