-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocVan.locallyCompact_nilrad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:19:49.899596+00:00
-- url     : https://prove2.me/submissions/fb33f393-660e-42b8-81f6-8dea4503cebf

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
theorem isClosed_nilrad_aux (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) :
    IsClosed (nilrad W₁ W₂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hW : ∀ W : Submodule ℂ (Fin n → ℂ), IsClosed (W : Set (Fin n → ℂ)) :=
    fun W => W.closed_of_finiteDimensional
  have hc : ∀ y : Fin n → ℂ, Continuous fun X : Matrix (Fin n) (Fin n) ℂ => X *ᵥ y :=
    fun y => Continuous.matrix_mulVec continuous_id continuous_const
  show IsClosed {X : Matrix (Fin n) (Fin n) ℂ | (∀ y, X *ᵥ y ∈ W₂) ∧ (∀ y ∈ W₂, X *ᵥ y ∈ W₁) ∧ ∀ y ∈ W₁, X *ᵥ y = 0}
  rw [Set.setOf_and, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.setOf_forall]; exact isClosed_iInter fun y => (hW W₂).preimage (hc y)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => (hW W₁).preimage (hc y)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (hc y) continuous_const

theorem solution (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) :
    LocallyCompactSpace (nilrad W₁ W₂) := by
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  exact (isClosed_nilrad_aux W₁ W₂).isClosedEmbedding_subtypeVal.locallyCompactSpace

