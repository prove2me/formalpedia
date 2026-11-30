-- Prove2me | solution 1 for GlobalTheory.ConjPoint.exists_pointHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:08:29.874133+00:00
-- url     : https://prove2.me/submissions/1db10158-aa18-43c6-8428-ba6ccd5f84fc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ConjPoint
open PeriodPair Polynomial WeierstrassCurve
namespace GlobalTheory.ConjPoint
theorem _root_.solution (W W' : WeierstrassCurve ℂ) (σ : ℂ ≃+* ℂ) (hW : W' = W.map (σ : ℂ →+* ℂ)) :
    ∃ s : W.toAffine.Point ≃+ W'.toAffine.Point,
      ∀ x y h, ∃ h', s (.some x y h) = .some (σ x) (σ y) h' := by
  subst hW
  refine ⟨AddEquiv.ofBijective (mapPoint W σ) ⟨?_, ?_⟩, fun x y h ↦ ⟨_, rfl⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro (_ | ⟨x, y, h⟩) e
    · rfl
    · exact (Affine.Point.some_ne_zero _ e).elim
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := σ.surjective x
      obtain ⟨y, rfl⟩ := σ.surjective y
      exact ⟨.some x y ((W.toAffine.map_nonsingular (σ : ℂ →+* ℂ).injective ..).mp h), rfl⟩
end GlobalTheory.ConjPoint
