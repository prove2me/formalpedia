-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.M.cD_cD
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T20:59:07.167602+00:00
-- url     : https://prove2.me/submissions/d9727222-5944-473e-947e-e5f4257a7a6b

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_6e.hex_03.Def_GroundTheory_HeightsAndTheta_Theta_FundDomain
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
open UpperTheory.ConvolutionTheory.R2.M
theorem solution (s t : (A F)ˣ) (g : G1 F) : cD s (cD t g) = cD (s * t) g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cD, mul_inv, mul_assoc, mul_comm, mul_left_comm]
