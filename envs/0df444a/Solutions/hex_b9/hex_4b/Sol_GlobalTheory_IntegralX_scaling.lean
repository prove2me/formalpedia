-- Prove2me | solution 1 for GlobalTheory.IntegralX.scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:16.826964+00:00
-- url     : https://prove2.me/submissions/bece08bd-99ca-4381-a797-7edc7a586674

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
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_IsHomothetic_weierstrassP_mul
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_6b.hex_bf.Thm_GlobalTheory_mem_lattice_periodPairOfTau
import Theorems.hex_a1.hex_87.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_8571fef95872
import Theorems.hex_c3.hex_3a.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_dbfeb170147e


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
theorem _root_.solution : ∀ (Λ : AddSubgroup ℂ) (ω₁ : ℂ) (τ : UpperHalfPlane), ω₁ ≠ 0 →
    JacobiThetaHalfCharacteristic.IsPeriodLattice Λ ω₁ (τ : ℂ) →
    g2 Λ = (GlobalTheory.periodPairOfTau τ).g₂ / ω₁ ^ 4 ∧ g3 Λ = (GlobalTheory.periodPairOfTau τ).g₃ / ω₁ ^ 6 ∧
    ∀ z : ℂ, z ∉ Λ → Formalism.MainNotions.StandardLatticesGL3.wpF Λ z = ThetaConstantWeber.wp τ (z / ω₁) / ω₁ ^ 2 := by
  intro Λ ω₁ τ hω hP
  have H := GlobalTheory.isHomothetic_scalePeriods (GlobalTheory.periodPairOfTau τ) ω₁ hω
  have hmem : ∀ z, z ∈ Λ ↔ z ∈ (GlobalTheory.scalePeriods (GlobalTheory.periodPairOfTau τ) ω₁ hω).lattice := by
    intro z
    have hz : ω₁ * (z / ω₁) = z := by field_simp
    rw [hP z, ← hz, H (z / ω₁), hz, GlobalTheory.mem_lattice_periodPairOfTau]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨n, m, by field_simp; ring⟩
    · rintro ⟨m, n, h⟩
      refine ⟨n, m, ?_⟩
      rw [← hz, ← h]
      ring
  obtain ⟨e2, e3, -, -, hw, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary _ Λ hmem
  refine ⟨by rw [e2, H.g₂_eq]; field_simp, by rw [e3, H.g₃_eq]; field_simp, fun z hz => ?_⟩
  have hz' : ω₁ * (z / ω₁) = z := by field_simp
  rw [(hw z hz).1]
  have h := H.weierstrassP_mul (z / ω₁)
  rw [hz'] at h
  rw [h]
  unfold ThetaConstantWeber.wp
  field_simp
end GlobalTheory.IntegralX
