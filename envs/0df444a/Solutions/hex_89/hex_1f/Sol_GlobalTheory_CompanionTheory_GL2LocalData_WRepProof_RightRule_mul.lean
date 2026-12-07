-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.WRepProof.RightRule.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:53.807092+00:00
-- url     : https://prove2.me/submissions/12439f14-6ebe-4210-9b60-916d2f2ee533

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
import Definitions.hex_f3.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesisStatement
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.WRepProof
namespace GlobalTheory.CompanionTheory.GL2LocalData.WRepProof
namespace RightRule
theorem _root_.solution {F X : Type} [Field F] {R : Matrix (Fin 2) (Fin 2) F → X → X} {S : Set X}
    (hS : ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → ∀ Φ ∈ S, R g Φ ∈ S)
    {h₁ h₂ : Matrix (Fin 2) (Fin 2) F} (p₁ : RightRule R S h₁) (p₂ : RightRule R S h₂) :
    RightRule R S (h₁ * h₂) := by
  refine ⟨by rw [Matrix.det_mul, p₁.1, p₂.1, one_mul], fun g hg Φ hΦ => ?_⟩
  have hΦ' := hS h₂ p₂.1 Φ hΦ
  rw [← mul_assoc, p₂.2 (g * h₁) (by rw [Matrix.det_mul, hg, p₁.1, one_mul]) Φ hΦ,
    p₁.2 g hg _ hΦ', p₂.2 h₁ p₁.1 Φ hΦ]
end RightRule
end GlobalTheory.CompanionTheory.GL2LocalData.WRepProof
