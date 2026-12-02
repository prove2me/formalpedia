-- Prove2me | solution 1 for CFCTransport.cfc_rpow_toCLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:47.868849+00:00
-- url     : https://prove2.me/submissions/d92232f5-f345-480f-aa29-5845c8f21572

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
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] (X : L ℋ) (p : ℝ) :
    (CFC.rpow X p).toContinuousLinearMap = CFC.rpow X.toContinuousLinearMap p := by
  let e := QuantumChannel.linearToContinuousEndStarAlgEquiv ℋ
  letI : IsScalarTower NNReal ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  letI : IsScalarTower NNReal ℂ (B ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let eNN : L ℋ ≃ₐ[NNReal] B ℋ := e.toAlgEquiv.restrictScalars NNReal
  change e (cfc (fun x : NNReal => x ^ p) X) =
    cfc (fun x : NNReal => x ^ p) (e X)
  by_cases hX : 0 ≤ X
  · have heX : (0 : B ℋ) ≤ e X := by
      exact (ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) X.toContinuousLinearMap).mp hX
    by_cases hf : ContinuousOn (fun x : NNReal => x ^ p) (spectrum NNReal X)
    · exact StarAlgHomClass.map_cfc (R := NNReal) (S := ℂ) e _ X hf
        (StarAlgEquiv.isometry e).continuous hX heX
    · have hf' : ¬ ContinuousOn (fun x : NNReal => x ^ p)
          (spectrum NNReal (e X)) := by
        rw [show e X = eNN X from rfl, AlgEquiv.spectrum_eq eNN X]
        exact hf
      rw [cfc_apply_of_not_continuousOn X hf,
        cfc_apply_of_not_continuousOn (e X) hf', map_zero]
  · have heX : ¬ (0 : B ℋ) ≤ e X := by
      intro heX
      exact hX ((ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) X.toContinuousLinearMap).mpr heX)
    rw [cfc_apply_of_not_predicate X hX,
      cfc_apply_of_not_predicate (e X) heX, map_zero]
end CFCTransport
