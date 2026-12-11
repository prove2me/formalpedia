-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps1_line
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:22:03.292637+00:00
-- url     : https://prove2.me/submissions/467a5391-31a0-465e-8337-81b1867997b2

theorem solution (a m : Nat) (_ha : 2 ≤ a) (hm : 2 ≤ m) :
    (8 * a * (m - 1) + 4 * (m - 1) = 4 * a * (m - 1) + 16 * (m - 1) ↔ a = 3) ∧
    (4 * (m - 1) * a = 12 * (m - 1) ↔ a = 3) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hm1 : 2 + r - 1 = r + 1 := by omega
  rw [hm1]
  have ha8 : 8 * a * (r + 1) = (2 * (4 * (r + 1))) * a := by
    calc 8 * a * (r + 1) = 8 * (r + 1) * a := Nat.mul_right_comm 8 a (r + 1)
      _ = (2 * 4) * (r + 1) * a := rfl
      _ = (2 * (4 * (r + 1))) * a := by rw [Nat.mul_assoc 2 4 (r + 1)]
  have ha4 : 4 * a * (r + 1) = 4 * (r + 1) * a := Nat.mul_right_comm 4 a (r + 1)
  have h8eq : (2 * (4 * (r + 1))) * a = 2 * (4 * (r + 1) * a) := Nat.mul_assoc 2 (4 * (r + 1)) a
  constructor
  · constructor
    · intro h
      rw [ha8, ha4, h8eq] at h
      have h3 : 4 * (r + 1) * a = 4 * (r + 1) * 3 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * (r + 1)) h3
    · intro rfl
      omega
  · constructor
    · intro h
      have h1 : 4 * (r + 1) * a = 4 * (r + 1) * 3 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * (r + 1)) h1
    · intro rfl
      omega
