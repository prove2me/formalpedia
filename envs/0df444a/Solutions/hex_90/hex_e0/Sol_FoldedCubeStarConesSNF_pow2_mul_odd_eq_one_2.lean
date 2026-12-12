-- Prove2me | solution 2 for FoldedCubeStarConesSNF.pow2_mul_odd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:22:15.519952+00:00
-- url     : https://prove2.me/submissions/34b1591c-f77c-4a2e-9533-4400cebd8c6f

theorem solution (k x y : Nat) (hxy : x * y = 2 ^ k) (hx : x % 2 = 1) : x = 1 := by
  induction k generalizing x y with
  | zero =>
    have h1 : x * y = 1 := by simpa using hxy
    have hy1 : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with rfl | hp
      · simp at h1
      · exact hp
    have : x ≤ x * y := Nat.le_mul_of_pos_right x hy1
    omega
  | succ j ih =>
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hxy
    have hyeven : y % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one y with he | ho
      · exact he
      · have hm : (x * y) % 2 = 1 := by rw [Nat.mul_mod, hx, ho]
        omega
    have hy2 : y = 2 * (y / 2) := by omega
    rw [hy2, Nat.mul_left_comm] at hxy
    have hdiv : x * (y / 2) = 2 ^ j := by omega
    exact ih x (y / 2) hdiv hx
