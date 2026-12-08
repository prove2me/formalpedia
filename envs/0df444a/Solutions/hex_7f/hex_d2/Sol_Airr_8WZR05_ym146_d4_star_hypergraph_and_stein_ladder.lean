-- Prove2me | solution 1 for Airr_8WZR05.ym146_d4_star_hypergraph_and_stein_ladder
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:11:45.523105+00:00
-- url     : https://prove2.me/submissions/6fcddd7a-2663-48bc-aecf-b9c53f805524

theorem solution :
    Nat.beq (8 + 24 + 32 + 8) 72 = true ∧
    Nat.beq (8 * 7 + 112 * 1) 168 = true ∧
    Nat.beq (14 * 1 + 6 * 7 + 36 * 2 + 8 * 7 + 112 * 1) (2 * 148) = true ∧
    Nat.beq (8 * 21 + 8 * 38 + 2 * 24) (4 * 130) = true ∧
    Nat.beq (12 * 24 + 12 * 60 + 16 * 21) (16 * 84) = true ∧
    Nat.beq (2 * 84) 168 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
