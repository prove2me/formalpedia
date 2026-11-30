-- Prove2me | solution 1 for GlobalTheory.IntegralX.discr_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:35.916242+00:00
-- url     : https://prove2.me/submissions/31d89217-e9d4-44bc-8b15-c60de684b556

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_b2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaCharHalfPeriodEqZeroIffStatement
import Definitions.hex_6c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfPeriodWeierstrassValueMemConjStatement
import Definitions.hex_8e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPeriodElement
import Theorems.hex_27.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_mem_latt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
noncomputable section
open GlobalTheory GlobalTheory.IntegralX
namespace GlobalTheory.IntegralX
theorem _root_.solution (hL : PeriodLatticeAgreement.LatticePeriodEta) {Λ : AddSubgroup ℂ} {ω₁ : ℂ} {τ : UpperHalfPlane}
    (hω : ω₁ ≠ 0) (hΛ : JacobiThetaHalfCharacteristic.IsPeriodLattice Λ ω₁ (τ : ℂ)) (hd : discr Λ = 1) :
    (2 * (Real.pi : ℂ) / ω₁) ^ 12 * ModularForm.eta (τ : ℂ) ^ 24 = 1 := by
  have e : Λ = PeriodLatticeAgreement.latt ω₁ (τ : ℂ) := by
    ext w
    rw [hΛ w, PeriodLatticeAgreement.mem_latt]
  rw [← hL.1 ω₁ τ hω, ← e, hd]
end GlobalTheory.IntegralX
