-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ProdId.resultant_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:05:40.162042+00:00
-- url     : https://prove2.me/submissions/36ed8e61-a19d-4bab-b90f-60ab7ca43bfb

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
namespace GlobalTheory.UnitLemma.ProdId
theorem _root_.solution {R : Type} [CommRing R] {p₁ p₂ r₁ r₂ : R[X]} (h₁ : p₁.Monic) (h₂ : p₂.Monic)
    (k₁ : r₁.Monic) (k₂ : r₂.Monic) :
    resultant (p₁ * r₁) (p₂ * r₂) =
      resultant p₁ p₂ * resultant r₁ r₂ * (resultant p₁ r₂ * resultant r₁ p₂) := by
  nontriviality R
  have e := resultant_mul_left p₁ r₁ (p₂ * r₂) _ le_rfl
  rw [← h₁.natDegree_mul k₁] at e
  rw [e, h₂.natDegree_mul k₂, resultant_mul_right _ _ _ _ le_rfl, resultant_mul_right _ _ _ _ le_rfl]
  ring
end GlobalTheory.UnitLemma.ProdId
