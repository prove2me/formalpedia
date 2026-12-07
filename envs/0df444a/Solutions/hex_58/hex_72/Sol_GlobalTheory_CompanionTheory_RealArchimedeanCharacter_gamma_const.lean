-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealArchimedeanCharacter.gamma_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:30.678986+00:00
-- url     : https://prove2.me/submissions/f5c1bcdf-3a62-4c3a-9822-1c9d8bf52f3e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_ofReal_cpow_exp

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealArchimedeanCharacter
open Ad3 Ad3.R
open RationalIdeles (realEquiv realUnitsEquiv)
namespace GlobalTheory.CompanionTheory.RealArchimedeanCharacter
theorem _root_.solution (k : ℕ) (s : ℂ) :
    Complex.Gammaℝ (2 * s) * ((1 / (4 * Real.pi : ℂ)) ^ (s + k - 1) * Complex.Gamma (s + k - 1)) = CC k * GG k s := by
  have hpi := Real.pi_pos
  have hl1 : Real.log (1 / (4 * Real.pi)) = -(2 * Real.log 2 + Real.log Real.pi) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hpi.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hpi.ne'
  have e1 : (1 / (4 * Real.pi : ℂ)) ^ (s + k - 1) = Complex.exp (-(2 * (Real.log 2 : ℂ) + (Real.log Real.pi : ℂ)) * (s + k - 1)) := by
    have : (1 / (4 * Real.pi : ℂ)) = ((1 / (4 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ofReal_cpow_exp (by positivity), hl1]
    push_cast; rfl
  have e2 : ∀ z : ℂ, (2 * Real.pi : ℂ) ^ (-z) = Complex.exp (-((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ)) * z) := by
    intro z
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ofReal_cpow_exp (by positivity), hl2]
    push_cast; congr 1; ring
  have e3 : (Real.pi : ℂ) ^ (-(2 * s) / 2) = Complex.exp (-(Real.log Real.pi : ℂ) * s) := by
    rw [ofReal_cpow_exp hpi]
    congr 1; ring
  rw [Complex.Gammaℝ_def, GG, Complex.Gammaℂ_def, Complex.Gammaℂ_def, e1, e2, e2, e3, CC,
    show 2 * s / 2 = s by ring]
  have key : Complex.exp (-(Real.log Real.pi : ℂ) * s) * Complex.exp (-(2 * (Real.log 2 : ℂ) + (Real.log Real.pi : ℂ)) * (s + k - 1)) =
      Complex.exp (-(Real.log 2 : ℂ) * ((k : ℂ) - 1)) * (Complex.exp (-((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ)) * s) *
        Complex.exp (-((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ)) * (s + k - 1))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  linear_combination (Complex.Gamma s * Complex.Gamma (s + k - 1)) * key
end GlobalTheory.CompanionTheory.RealArchimedeanCharacter
