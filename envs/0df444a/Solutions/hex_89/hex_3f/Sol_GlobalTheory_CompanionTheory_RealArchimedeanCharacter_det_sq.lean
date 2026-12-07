-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealArchimedeanCharacter.det_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:36.571576+00:00
-- url     : https://prove2.me/submissions/c36c53fe-4bd0-4ab3-abd4-b17954de26fa

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
import Theorems.hex_ec.hex_a1.Thm_GroundTheory_Automorphic_GL2Classical_realPart_orthogonal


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
theorem _root_.solution (κ : KA) :
    ((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) = 1 ∨ ((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) = -1 := by
  obtain ⟨h00, h11, h01⟩ := GroundTheory.Automorphic.GL2Classical.realPart_orthogonal κ.2
  have hd : ((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) =
      realPart κ.1 0 0 * realPart κ.1 1 1 - realPart κ.1 0 1 * realPart κ.1 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have h2 : ((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) ^ 2 = 1 := by
    rw [hd]
    have : (realPart κ.1 0 0 * realPart κ.1 1 1 - realPart κ.1 0 1 * realPart κ.1 1 0) ^ 2 =
        (realPart κ.1 0 0 ^ 2 + realPart κ.1 0 1 ^ 2) * (realPart κ.1 1 0 ^ 2 + realPart κ.1 1 1 ^ 2) -
          (realPart κ.1 0 0 * realPart κ.1 1 0 + realPart κ.1 0 1 * realPart κ.1 1 1) ^ 2 := by ring
    rw [this, h00, h11, h01]; norm_num
  have h3 : (((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) - 1) * (((GeneralLinearGroup.det (realPart κ.1) : ℝˣ) : ℝ) + 1) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · left; linarith
  · right; linarith
end GlobalTheory.CompanionTheory.RealArchimedeanCharacter
