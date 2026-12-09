-- Prove2me | solution 1 for Airr_9ECAY2.thm2_os_rp_simplex_and_plane_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:53:24.535891+00:00
-- url     : https://prove2.me/submissions/c24f5eab-cd24-41a0-90ee-195acf85f06c

theorem solution :
    (1 : Nat) % 2 = 1 ∧
    (0 : Nat) + 0 = 0 ∧
    (3 : Nat) = 3 ∧
    (12 : Nat) = 12 ∧
    (36 : Nat) = 12 + 24 ∧
    (8 : Nat) = 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
