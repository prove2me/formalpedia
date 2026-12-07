-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEigen.upm_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:58:31.027477+00:00
-- url     : https://prove2.me/submissions/71b32b7f-7371-4e7d-82cf-b4dee1b497ac

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R
theorem solution {F : Type} [Field F] (ϖ : Fˣ) (b b' : F) :
    upm ϖ b' * uni2 (((ϖ⁻¹ : Fˣ) : F) * (b - b')) = upm ϖ b := by 
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upm, uni2, dg2, Matrix.mul_apply, Fin.sum_univ_two]
