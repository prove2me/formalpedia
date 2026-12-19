-- Prove2me | solution 1 for CVQKD.Integration.actual_covariance_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:54.544606+00:00
-- url     : https://prove2.me/submissions/b21a99b7-3bff-4acb-88b1-8c844d7851d3

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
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
import Theorems.hex_e0.hex_43.Thm_CVQKD_Resolution_measurable_matrix_inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

/-! Measurable physical thresholds and the exact original domination exponent.
All definitions use total scalar functions; no exceptional covariance is logged. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

theorem solution :
    Measurable aliceVariance ∧ Measurable bobVariance ∧ Measurable recordedCorrelation := by
  let : SecondCountableTopology ParameterMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hl : Measurable leftCovariance :=
    CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ * Λ.conjTranspose) by fun_prop).measurable
  have hr : Measurable rightCovariance :=
    CVQKD.Resolution.measurable_matrix_inverse.comp
      (show Continuous (fun Λ : ParameterMatrix => 1 - Λ.conjTranspose * Λ) by fun_prop).measurable
  have hc : Measurable crossCovariance := hl.mul measurable_id
  constructor
  · unfold aliceVariance; fun_prop
  constructor
  · unfold bobVariance; fun_prop
  · unfold recordedCorrelation; fun_prop
