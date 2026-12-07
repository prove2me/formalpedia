-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSKernel.dt_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:05:41.311871+00:00
-- url     : https://prove2.me/submissions/0ec03146-f9b5-48f1-a12d-e480ee99057d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (r₁ r₃ v : Fin 2 → F) : dt r₁ (mt r₁ r₃ *ᵥ v) = (sw (dt r₁ r₃) *ᵥ v) 0 := by
  simp [RSKernel.mt, dt, sw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring
