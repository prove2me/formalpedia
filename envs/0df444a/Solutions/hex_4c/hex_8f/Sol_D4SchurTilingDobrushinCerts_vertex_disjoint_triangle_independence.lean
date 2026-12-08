-- Prove2me | solution 1 for D4SchurTilingDobrushinCerts.vertex_disjoint_triangle_independence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:57:05.076488+00:00
-- url     : https://prove2.me/submissions/5313c5a1-791e-442c-b202-c12fa6cf6d97

theorem solution :
    (Nat.blt 3 (2 + 2) = true) ∧
    (Nat.blt 1280 2048 = true) ∧
    (Nat.blt 2048 4096 = true) := by
  exact ⟨rfl, rfl, rfl⟩
