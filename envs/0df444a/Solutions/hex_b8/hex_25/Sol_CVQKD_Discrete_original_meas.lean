-- Prove2me | solution 1 for CVQKD.Discrete.original_meas
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:22:21.108468+00:00
-- url     : https://prove2.me/submissions/dedb72d3-e259-45e6-b8f1-eeaa84c6fb90

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e7.hex_fb.Thm_CVQKD_Discrete_bobAmplitude_joint
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open MeasureTheory.Measure CVQKD.Integration
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem solution : Wave.Meas (normalizedMeasure n η) (originalWave n) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  have ht := measurable_gaussianDensity_comp n actual_covariance_measurable.2.1
  have hs : Measurable (fun p : ParameterMatrix × Outcome n => bobFactor p.1 p.2) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const (a := Real.pi^n)).mul ht).sqrt
  exact hs.aestronglyMeasurable.smul (bobAmplitude_joint hn h0 h1)
