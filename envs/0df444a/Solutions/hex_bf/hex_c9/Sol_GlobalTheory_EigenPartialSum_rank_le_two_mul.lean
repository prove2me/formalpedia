-- Prove2me | solution 1 for GlobalTheory.EigenPartialSum.rank_le_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:16:58.534509+00:00
-- url     : https://prove2.me/submissions/4b7d1480-f78c-4bb1-93e2-c6a0ea0bf1f8

import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ)
    (h0 : ∀ a b, ε a = ε b → Y a b = 0) (c : Bool) :
    Y.rank ≤ 2 * (univ.filter fun a => ε a = c).card  := by
  classical
  have hadd : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    have h1 : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := LinearMap.ext (fun x => by simp [Matrix.add_mulVec])
    unfold Matrix.rank
    rw [h1]
    calc Module.finrank ℂ (LinearMap.range (A.mulVecLin + B.mulVecLin))
        ≤ Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
          Submodule.finrank_mono (LinearMap.range_add_le _ _)
      _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
  have hne : ∀ a b, ε a ≠ c → ε b ≠ c → ε a = ε b := by
    intro a b ha hb
    cases h1 : ε a <;> cases h2 : ε b <;> cases c <;> simp_all
  obtain ⟨D1, hD1⟩ : ∃ D1 : Matrix (Fin n) (Fin n) ℂ, D1 = Matrix.diagonal (fun a => if ε a = c then (1 : ℂ) else 0) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : Matrix (Fin n) (Fin n) ℂ, D2 = Matrix.diagonal (fun a => if ε a = c then (0 : ℂ) else 1) := ⟨_, rfl⟩
  have hY : Y = D1 * Y + D2 * Y * D1 := by
    ext a b
    simp only [hD1, hD2, Matrix.add_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases ha : ε a = c
    · simp [ha]
    · by_cases hb : ε b = c
      · simp [ha, hb]
      · simp [ha, hb, h0 a b (hne a b ha hb)]
  have hr : D1.rank = (Finset.univ.filter fun a => ε a = c).card := by
    rw [hD1, Matrix.rank_diagonal]
    simp [Fintype.card_subtype]
  calc Y.rank = (D1 * Y + D2 * Y * D1).rank := congrArg Matrix.rank hY
    _ ≤ (D1 * Y).rank + (D2 * Y * D1).rank := hadd _ _
    _ ≤ D1.rank + D1.rank := add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    _ = 2 * (Finset.univ.filter fun a => ε a = c).card := by rw [hr]; ring

