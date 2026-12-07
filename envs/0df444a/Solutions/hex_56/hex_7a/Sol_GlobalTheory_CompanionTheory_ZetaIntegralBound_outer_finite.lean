-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaIntegralBound.outer_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:03.422324+00:00
-- url     : https://prove2.me/submissions/597f945e-dcfa-406e-b9df-8f1ed14292ab

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Definitions.hex_34.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBounded
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
import Theorems.hex_32.hex_24.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_cont_det
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_measurable_Ck
import Theorems.hex_68.hex_f4.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_measurable_Ck_right
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_inner_eq
import Theorems.hex_5f.hex_ab.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_factor_le
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_0d.hex_b4.Thm_Formalism_HN_Rerealization_inner_eq
import Theorems.hex_df.hex_5e.Thm_Formalism_LFunctionChainParameters_characterSumData_inner_eq
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_ff.hex_a9.Thm_GlobalTheory_T_lintegral_bounded_modulus_power_finite
import Theorems.hex_ed.hex_55.Thm_GlobalTheory_T_lintegral_det_second_vector_finite
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaIntegralBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.ZetaIntegralBound
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∀ R B σ ε : ℝ, 0 < ε → 2 * ε < σ → ε < 1 / 2 →
  ∫⁻ g, ENNReal.ofReal ((modulus (g.val).det : ℝ) ^ (σ + 1 / 2)) *
    ∫⁻ p, ENNReal.ofReal (wR p) * ENNReal.ofReal (Mj R B σ ε g p) ∂mIw ψ ∂LFS.hG ψ < ⊤ := by
  intro F _ _ _ _ _ _ ψ hψ R B σ ε h0 h1 h2
  haveI : (LFS.hG ψ).IsHaarMeasure := by unfold LFS.hG; infer_instance
  haveI : SFinite (LFS.hG ψ) := by unfold LFS.hG; infer_instance
  have hKc : IsCompact (K2 F) := GLnLocal.isCompact_integralGL F 2
  have hKm : MeasurableSet (K2 F) := hKc.isClosed.measurableSet
  have hA₁ : (∫⁻ a, Af B (σ - 2 * ε) a ∂multHaar F) < ⊤ :=
    GlobalTheory.T.lintegral_bounded_modulus_power_finite F ψ hψ B (σ - 2 * ε) (by linarith)
  have hA₂ : (∫⁻ b, Af R (2 * σ) b ∂multHaar F) < ⊤ :=
    GlobalTheory.T.lintegral_bounded_modulus_power_finite F ψ hψ R (2 * σ) (by linarith)
  have hT : (∫⁻ g, Set.indicator (ball2 R) (fun g : GL (Fin 2) F => ENNReal.ofReal
      ((modulus (g.val).det : ℝ) ^ (σ + 1 - ε) * mx (e2r g) ^ (-(1 - 2 * ε)))) g ∂LFS.hG ψ) < ⊤ :=
    GlobalTheory.T.lintegral_det_second_vector_finite F ψ hψ R (σ + 1 - ε) (1 - 2 * ε) (by linarith) (by linarith) (by linarith)
  set A₁ := ∫⁻ a, Af B (σ - 2 * ε) a ∂multHaar F
  set A₂ := ∫⁻ b, Af R (2 * σ) b ∂multHaar F
  set H := Set.indicator (ball2 R) (fun g : GL (Fin 2) F => ENNReal.ofReal
      ((modulus (g.val).det : ℝ) ^ (σ + 1 - ε) * mx (e2r g) ^ (-(1 - 2 * ε))))
  set T := ∫⁻ g, H g ∂LFS.hG ψ
  set D := fun g : GL (Fin 2) F => ENNReal.ofReal ((modulus (g.val).det : ℝ) ^ (σ + 1 / 2))
  have hD : Measurable D := ENNReal.measurable_ofReal.comp
    (cont_det.measurable.pow_const _)
  have hJ : Measurable (Function.uncurry fun (g k : GL (Fin 2) F) => D g * Ck R ε g k) :=
    (hD.comp measurable_fst).mul (measurable_Ck R ε)
  have hAA : A₁ * A₂ ≠ ⊤ := (ENNReal.mul_lt_top hA₁ hA₂).ne
  have step : ∀ g : GL (Fin 2) F, D g *
      ∫⁻ p, ENNReal.ofReal (wR p) * ENNReal.ofReal (Mj R B σ ε g p) ∂mIw ψ =
      (A₁ * A₂) * ∫⁻ k, D g * Ck R ε g k ∂(LFS.hG ψ).restrict (K2 F) := by
    intro g
    have hC : Measurable (Ck (F := F) R ε g) := measurable_Ck_right R ε g
    rw [inner_eq, lintegral_const_mul _ hC]
    ring
  have hin : ∀ k ∈ K2 F, ∫⁻ g, D g * Ck R ε g k ∂LFS.hG ψ ≤ T := by
    intro k hk
    calc ∫⁻ g, D g * Ck R ε g k ∂LFS.hG ψ ≤ ∫⁻ g, H (k * g) ∂LFS.hG ψ :=
          lintegral_mono fun g => factor_le hk g
      _ = T := lintegral_mul_left_eq_self H k
  have hfin : (LFS.hG ψ).restrict (K2 F) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hKc.measure_lt_top
  calc ∫⁻ g, D g * ∫⁻ p, ENNReal.ofReal (wR p) * ENNReal.ofReal (Mj R B σ ε g p) ∂mIw ψ ∂LFS.hG ψ
      = ∫⁻ g, (A₁ * A₂) * ∫⁻ k, D g * Ck R ε g k ∂(LFS.hG ψ).restrict (K2 F) ∂LFS.hG ψ :=
        lintegral_congr step
    _ = (A₁ * A₂) * ∫⁻ g, ∫⁻ k, D g * Ck R ε g k ∂(LFS.hG ψ).restrict (K2 F) ∂LFS.hG ψ :=
        lintegral_const_mul' _ _ hAA
    _ = (A₁ * A₂) * ∫⁻ k, ∫⁻ g, D g * Ck R ε g k ∂LFS.hG ψ ∂(LFS.hG ψ).restrict (K2 F) := by
        rw [lintegral_lintegral_swap hJ.aemeasurable]
    _ ≤ (A₁ * A₂) * ∫⁻ _k, T ∂(LFS.hG ψ).restrict (K2 F) := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' hKm hin)
    _ = (A₁ * A₂) * (T * (LFS.hG ψ).restrict (K2 F) Set.univ) := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hA₁ hA₂) (ENNReal.mul_lt_top hT hfin)
end GlobalTheory.CompanionTheory.ZetaIntegralBound
