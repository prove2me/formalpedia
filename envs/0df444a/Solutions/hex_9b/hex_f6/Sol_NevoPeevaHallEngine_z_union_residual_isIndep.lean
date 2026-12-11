-- Prove2me | solution 1 for NevoPeevaHallEngine.z_union_residual_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:58:18.508607+00:00
-- url     : https://prove2.me/submissions/6e4a225f-18e4-4352-b77b-24ea78360a25

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine
theorem neighbor_iff {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = true ↔ ∃ u, X u = true ∧ G.adj u v = true := by
  unfold neighbor
  have : ∀ (m : Nat) (p : Fin m → Bool), anyFin m p = true ↔ ∃ i, p i = true := by
    intro m
    induction m with
    | zero => intro p; simp [anyFin]
    | succ k ih =>
      intro p
      simp only [anyFin, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, h⟩
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val = k
        · left; have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
          rw [← this]; exact hi
        · right; exact ⟨⟨i.val, by omega⟩, hi⟩
  rw [this]; simp

theorem solution {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hz : IsIndep G z) (hW : IsIndep G W) :
    IsIndep G (fun v => z v || residualPart G z W v) := by
  intro u v hu hv
  cases hadj : G.adj u v with
  | false => rfl
  | true =>
    have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    simp only [residualPart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu hv
    rcases hu with hzu | ⟨⟨hWu, hnzu⟩, hnu⟩ <;> rcases hv with hzv | ⟨⟨hWv, hnzv⟩, hnv⟩
    · rw [hz u v hzu hzv] at hadj; exact absurd hadj (by simp)
    · have : neighbor G z v = true := (neighbor_iff G z v).2 ⟨u, hzu, hadj⟩
      rw [this] at hnv; exact absurd hnv (by simp)
    · have : neighbor G z u = true := (neighbor_iff G z u).2 ⟨v, hzv, hadj'⟩
      rw [this] at hnu; exact absurd hnu (by simp)
    · rw [hW u v hWu hWv] at hadj; exact absurd hadj (by simp)
