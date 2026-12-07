-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Unfolding.Bq_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:00.228484+00:00
-- url     : https://prove2.me/submissions/fb43e8f2-206c-4c00-b885-0c27cc81bdac

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_b8.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBoundStatement
import Definitions.hex_79.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVectorGaugeBoundStatement
import Definitions.hex_ac.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupportStatement
import Definitions.hex_3b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBoundStatement
import Definitions.hex_bd.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrandStatement
import Definitions.hex_c6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegralStatement
import Definitions.hex_27.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralTranslateInvarianceStatement
import Definitions.hex_66.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFiniteStatement
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_65.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFirstHypothesis
import Theorems.hex_0b.hex_e2.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_second_row_unipotent_invariant
import Theorems.hex_5b.hex_f0.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_det_unipotent_adele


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Unfolding
theorem _root_.solution (ψ : AddChar F Circle) {W₀ W' : GL (Fin 2) F → ℂ} (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ)
    (h₀ : ∀ x g, W₀ (uni2 x * g) = (ψ x : ℂ) * W₀ g) (h₁ : ∀ x g, W' (uni2 x * g) = (ψ⁻¹ x : ℂ) * W' g)
    (g : GL (Fin 2) F) (x : F) (h : GL (Fin 2) F) :
    Bq ψ W₀ W' Φ s g (uni2 x * h) = Bq ψ W₀ W' Φ s g h := by
  have hc : (ψ x : ℂ) * (ψ⁻¹ x : ℂ) = 1 := by
    rw [← Circle.coe_mul, AddChar.inv_apply', mul_inv_cancel, Circle.coe_one]
  unfold Bq
  rw [h₀ x h, mul_assoc (uni2 x) h g, h₁ x (h * g), second_row_unipotent_invariant, map_mul, GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.det_unipotent_adele, one_mul]
  linear_combination (W₀ h * W' (h * g) * pFT ψ Φ g.val (e2r h) * mp (GeneralLinearGroup.det h) s) * hc
end GlobalTheory.CompanionTheory.GL2Unfolding
