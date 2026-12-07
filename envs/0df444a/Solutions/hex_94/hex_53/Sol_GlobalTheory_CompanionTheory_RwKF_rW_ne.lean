-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RwKF.rW_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:47.883355+00:00
-- url     : https://prove2.me/submissions/dec3ca34-3834-440b-a00d-ded781ead766

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RwKF
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]
namespace GlobalTheory.CompanionTheory.RwKF
theorem _root_.solution (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (a b d : F) {c : F} (hc : c ≠ 0) (z : E) :
    Ad3.K.GL2LocalData.rW χ σ μ 1 a b c d intInd z = nsg E (-c) * (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) *
      ((χ (a * Algebra.norm F z / c) : ℂ) *
        ∫ u : E, (χ (d / c * Algebra.norm F u
          - Algebra.trace F E ((σ z * algebraMap F E c⁻¹) * u)) : ℂ) * intInd u ∂μ) := by
  unfold Ad3.K.GL2LocalData.rW
  rw [if_neg hc, one_mul]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have ht : Algebra.trace F E (σ z * algebraMap F E c⁻¹ * u) = c⁻¹ * Algebra.trace F E (σ z * u) := by
    rw [show σ z * algebraMap F E c⁻¹ * u = c⁻¹ • (σ z * u) by rw [Algebra.smul_def]; ring,
      map_smul, smul_eq_mul]
  have harg : (a * Algebra.norm F z + d * Algebra.norm F u - Algebra.trace F E (σ z * u)) / c =
      a * Algebra.norm F z / c + (d / c * Algebra.norm F u
        - Algebra.trace F E (σ z * algebraMap F E c⁻¹ * u)) := by
    rw [ht]
    field_simp
    ring
  beta_reduce
  rw [harg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
end GlobalTheory.CompanionTheory.RwKF
