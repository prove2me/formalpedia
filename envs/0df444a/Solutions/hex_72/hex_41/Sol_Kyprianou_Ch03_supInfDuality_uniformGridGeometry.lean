-- Prove2me | solution 1 for Kyprianou.Ch03.supInfDuality_uniformGridGeometry
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:07:25.413322+00:00
-- url     : https://prove2.me/submissions/17bf1cec-f054-4057-8c63-387c2de6426e

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem solution
    (m : ℕ) (hm : 0 < m) (t : NNReal) :
    let q : Fin (m + 1) → NNReal :=
      fun i => (i.val : NNReal) * (t / (m : NNReal))
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last m) = t ∧
      (∀ i, q i ≤ t) ∧
      Set.range (fun i => t - q i) = Set.range q := by
  intro q
  have hm0 : (m : NNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hlast : (m : NNReal) * (t / (m : NNReal)) = t := mul_div_cancel₀ t hm0
  have hsum : ∀ i : Fin (m + 1), q i + q i.rev = t := by
    intro i
    simp only [q, Fin.val_rev]
    rw [← add_mul, ← Nat.cast_add]
    have : i.val + (m + 1 - (i.val + 1)) = m := by omega
    rw [this, hlast]
  have hsub : ∀ i : Fin (m + 1), t - q i = q i.rev := by
    intro i
    rw [← hsum i, add_tsub_cancel_left]
  have hle : ∀ i, q i ≤ t := fun i => by
    rw [← hsum i]; exact le_self_add
  refine ⟨?_, ?_, ?_, hle, ?_⟩
  · intro i j hij
    simp only [q]
    gcongr
    exact_mod_cast (Fin.le_iff_val_le_val.mp hij)
  · simp [q]
  · simp only [q, Fin.val_last]; exact hlast
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, (hsub i).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨i.rev, ?_⟩
      simp only
      rw [hsub, Fin.rev_rev]
