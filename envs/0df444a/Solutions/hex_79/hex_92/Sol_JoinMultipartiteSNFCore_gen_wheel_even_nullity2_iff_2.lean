-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_even_nullity2_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:17:41.589226+00:00
-- url     : https://prove2.me/submissions/ca942ca9-e557-4894-add6-ae6808f7e6f6

theorem solution (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a ≥ 2 ∧ (a - 2) * s = 2 * (a - 1)) ↔ ((a = 3 ∧ s = 4) ∨ (a = 4 ∧ s = 3)) := by
  constructor
  · rintro ⟨ha2, heq⟩
    have hfac : (a - 2) * (s - 2) = 2 := by
      have hs2 : s = (s - 2) + 2 := by omega
      rw [hs2, Nat.mul_add] at heq
      omega
    have ha_le : a - 2 ≤ 2 := by
      cases hs_eq : s - 2 with
      | zero => rw [hs_eq, Nat.mul_zero] at hfac; omega
      | succ t =>
        have : a - 2 ≤ (a - 2) * (t + 1) := Nat.le_mul_of_pos_right (a - 2) (by omega)
        rw [← hs_eq, hfac] at this
        exact this
    have ha_pos : a - 2 ≥ 1 := by
      cases ha_eq : a - 2 with
      | zero => rw [ha_eq, Nat.zero_mul] at hfac; omega
      | succ _ => omega
    have hcases : a = 3 ∨ a = 4 := by omega
    rcases hcases with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, by decide⟩
    · exact ⟨by omega, by decide⟩
