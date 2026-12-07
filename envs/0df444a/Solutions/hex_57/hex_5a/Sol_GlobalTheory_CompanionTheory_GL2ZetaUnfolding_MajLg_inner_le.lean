-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.inner_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:14:23.230509+00:00
-- url     : https://prove2.me/submissions/1ef0ea8d-10f4-410b-9f27-c18b981ab898

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
import Theorems.hex_40.hex_b4.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_pointwise
import Theorems.hex_a5.hex_1a.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_isClosed_ballS
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_db.hex_29.Thm_GroundTheory_LocalField_lintegral_comp_mul_left
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
theorem _root_.solution (ψ : AddChar F Circle) (W₂ : GL (Fin 2) F → ℂ)
    (hN : ∀ x g, ‖W₂ (uni2 x * g)‖ = ‖W₂ g‖) (hZ : ∀ (a : Fˣ) g, ‖W₂ (dg2 a a * g)‖ = ‖W₂ g‖)
    {τ R C B δ : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hB : ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2, ‖W₂ (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ δ ∧
      (W₂ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B))
    (a a' b' : Fˣ) {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    ∫⁻ x, ENNReal.ofReal (wR ((a', b', k) : Fˣ × Fˣ × GL (Fin 2) F)) *
        fL W₂ τ R a (uni2 x * hI (a', b', k)) ∂selfDualMeasure ψ ≤
      ENNReal.ofReal C * selfDualMeasure ψ (ballS R : Set F) * Gm τ R B δ a (a', b') := by
  have hT := (isClosed_ballS (F := F) R).measurableSet
  have hv0 : (modulus (b' : F) : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.2 (modulus_ne_zero b'.ne_zero)
  have hm : Measurable fun x : F => (ballS R : Set F).indicator (1 : F → ENNReal) ((b' : F) * x) :=
    (measurable_one.indicator hT).comp (measurable_const_mul _)
  calc _ ≤ ∫⁻ x, ((modulus (b' : F) : ENNReal) * ENNReal.ofReal C * Gm τ R B δ a (a', b')) *
        (ballS R : Set F).indicator 1 ((b' : F) * x) ∂selfDualMeasure ψ :=
        lintegral_mono fun x => pointwise W₂ hN hZ hC hR hB a a' b' hk x
    _ = ((modulus (b' : F) : ENNReal) * ENNReal.ofReal C * Gm τ R B δ a (a', b')) *
        (((modulus (b' : F) : ENNReal))⁻¹ * selfDualMeasure ψ (ballS R : Set F)) := by
        rw [lintegral_const_mul _ hm,
          lintegral_comp_mul_left (selfDualMeasure ψ) b'.ne_zero ((ballS R : Set F).indicator 1),
          lintegral_indicator_one hT]
    _ = _ := by
        have h1 : (modulus (b' : F) : ENNReal) * ((modulus (b' : F) : ENNReal))⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hv0 ENNReal.coe_ne_top
        calc _ = ((modulus (b' : F) : ENNReal) * ((modulus (b' : F) : ENNReal))⁻¹) *
              (ENNReal.ofReal C * selfDualMeasure ψ (ballS R : Set F) * Gm τ R B δ a (a', b')) := by ring
          _ = _ := by rw [h1, one_mul]
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
