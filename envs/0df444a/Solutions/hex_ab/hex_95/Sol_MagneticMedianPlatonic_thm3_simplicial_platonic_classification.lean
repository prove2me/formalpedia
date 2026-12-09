-- Prove2me | solution 1 for MagneticMedianPlatonic.thm3_simplicial_platonic_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:59:53.157617+00:00
-- url     : https://prove2.me/submissions/6ace4342-2ce6-4f4a-8ed2-0a66ab1cfd12

theorem solution (d n e F : Int)
    (hd : 3 ≤ d) (hn : 4 ≤ n)
    (hreg : d * n = 2 * e) (htri : 2 * e = 3 * F) (heuler : n - e + F = 2) :
    ((6 - d) * n = 12) ∧
    ((d = 3 ∧ n = 4 ∧ F = 4) ∨ (d = 4 ∧ n = 6 ∧ F = 8) ∨ (d = 5 ∧ n = 12 ∧ F = 20)) := by
  have hF : F = 2 * n - 4 := by omega
  have he : e = 3 * n - 6 := by omega
  have hprod : (6 - d) * n = 12 := by
    rw [Int.sub_mul]
    omega
  have hd_le5 : d ≤ 5 := by
    rcases Int.le_total d 5 with h | h
    · exact h
    · rcases Int.le_total d 5 with h' | _
      · exact h'
      · have hd6 : d = 5 ∨ 6 ≤ d := by omega
        rcases hd6 with rfl | h6
        · omega
        · have hle : (6 - d) * n ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
  have hcases : (d = 3 ∧ n = 4 ∧ F = 4) ∨ (d = 4 ∧ n = 6 ∧ F = 8) ∨ (d = 5 ∧ n = 12 ∧ F = 20) := by
    have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · left; refine ⟨rfl, by omega, by omega⟩
    · right; left; refine ⟨rfl, by omega, by omega⟩
    · right; right; refine ⟨rfl, by omega, by omega⟩
  exact ⟨hprod, hcases⟩
