-- Prove2me | solution 1 for CFCTransport.cfc_log_toCLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:03.03116+00:00
-- url     : https://prove2.me/submissions/c2c5c194-4065-483e-8550-e3cff8096562

import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport

set_option autoImplicit true
open CFCTransport
open QuantumState
universe u
namespace CFCTransport
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] (X : L ℋ) :
    (CFC.log X).toContinuousLinearMap = CFC.log X.toContinuousLinearMap := by
  let e := QuantumChannel.linearToContinuousEndStarAlgEquiv ℋ
  letI : IsScalarTower ℝ ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  letI : IsScalarTower ℝ ℂ (B ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let eR : L ℋ ≃ₐ[ℝ] B ℋ := e.toAlgEquiv.restrictScalars ℝ
  change e (cfc Real.log X) = cfc Real.log (e X)
  by_cases hX : IsSelfAdjoint X
  · have heX : IsSelfAdjoint (e X) := hX.map e
    by_cases hf : ContinuousOn Real.log (spectrum ℝ X)
    · exact StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) e _ X hf
        (StarAlgEquiv.isometry e).continuous hX heX
    · have hf' : ¬ ContinuousOn Real.log (spectrum ℝ (e X)) := by
        rw [show e X = eR X from rfl, AlgEquiv.spectrum_eq eR X]
        exact hf
      rw [cfc_apply_of_not_continuousOn X hf,
        cfc_apply_of_not_continuousOn (e X) hf', map_zero]
  · have heX : ¬ IsSelfAdjoint (e X) := by
      intro heX
      apply hX
      simpa using heX.map e.symm
    rw [cfc_apply_of_not_predicate X hX,
      cfc_apply_of_not_predicate (e X) heX, map_zero]
end CFCTransport
