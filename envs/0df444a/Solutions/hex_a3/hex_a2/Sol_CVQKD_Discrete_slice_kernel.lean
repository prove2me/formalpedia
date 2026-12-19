-- Prove2me | solution 1 for CVQKD.Discrete.slice_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:34:13.542948+00:00
-- url     : https://prove2.me/submissions/4ff844ee-c615-4d58-9772-dd501e00a771

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_d7.hex_15.Thm_CVQKD_Discrete_slice_optical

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

theorem solution {x r : ℝ} (hx : x < 1)
    (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) :
    let p := unconditionalWeight Λ k
    let m := conditionalDisplacement Λ y
    let g := gaussianDensity 1 (bobVariance Λ) y
    let c := (1-conditionalRatio Λ)^x / r
    g * ((c * p^(-x) / p) *
      (testWindow r m z * ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2)) =
        c * Real.pi⁻¹ * testWindow r m z * weightedKernel Λ x z y k := by
  dsimp only [weightedKernel]
  rw [← scalar_normalize (unconditionalWeight_nonneg Λ hΛ k) hx]
  have ht := slice_optical hΛ y z k
  generalize (1 - conditionalRatio Λ)^x / r = c
  linear_combination c * testWindow r (conditionalDisplacement Λ y) z *
    (unconditionalWeight Λ k ^ (-x) / unconditionalWeight Λ k) * ht
