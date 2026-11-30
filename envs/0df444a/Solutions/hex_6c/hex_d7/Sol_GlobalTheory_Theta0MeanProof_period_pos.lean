-- Prove2me | solution 1 for GlobalTheory.Theta0MeanProof.period_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:21:32.848627+00:00
-- url     : https://prove2.me/submissions/24db6a40-378c-4ad0-86f5-18049bf4f10d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePair
import Definitions.hex_ec.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReduced
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UniformizationHolds
import Definitions.hex_29.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPeriodElementStatement
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormThetaCharTermLe
import Definitions.hex_33.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPeriodLatticeIff
import Theorems.hex_88.hex_04.Thm_GlobalTheory_Theta0MeanProof_lemA
import Theorems.hex_e9.hex_44.Thm_GlobalTheory_Theta0MeanProof_isPeriodLattice_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanProof
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
open scoped nonZeroDivisors
namespace GlobalTheory.Theta0MeanProof
theorem _root_.solution (hP : PeriodLatticeAgreement.LatticePeriodEta) (D : D7) (c : (Ideal (𝓞 D.host.K))⁰) :
    0 < ClassMeanPeriods.period D c := by
  have hc : (c : Ideal (𝓞 D.host.K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero c
  obtain ⟨-, ω₁, τ, hω, hτ, hL, -, -⟩ := lemA D c hc 1 one_ne_zero
  rw [isPeriodLattice_iff] at hL
  have hA := hP.2.1 ω₁ ⟨τ, hτ⟩ hω
  have hD := hP.1 ω₁ ⟨τ, hτ⟩ hω
  change area (PeriodLatticeAgreement.latt ω₁ τ) = ‖ω₁‖ ^ 2 * τ.im at hA
  change discr (PeriodLatticeAgreement.latt ω₁ τ) = (2 * (Real.pi : ℂ) / ω₁) ^ 12 * ModularForm.eta τ ^ 24 at hD
  have he : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hdn : discr (lamOf D c 1) ≠ 0 := by
    rw [hL, hD]
    have : (2 * (Real.pi : ℂ) / ω₁) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) hω
    exact mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ he)
  have har : 0 < area (lamOf D c 1) := by
    rw [hL, hA]; have := norm_pos_iff.2 hω; positivity
  unfold ClassMeanPeriods.period
  have := norm_pos_iff.2 hdn
  have := Real.pi_pos
  positivity
end GlobalTheory.Theta0MeanProof
