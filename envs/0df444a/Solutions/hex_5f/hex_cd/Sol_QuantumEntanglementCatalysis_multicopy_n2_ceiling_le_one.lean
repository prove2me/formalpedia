-- Prove2me | solution 1 for QuantumEntanglementCatalysis.multicopy_n2_ceiling_le_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:35:12.820123+00:00
-- url     : https://prove2.me/submissions/6eae9f29-8e5f-487c-abbe-8b9f5c8c7671

theorem solution (r a b : Int)
    (hr : 2 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    (r + 1) * (b * b) - (2 * r * a * b - (r - 1) * (a * a))
      = (b - a) * ((r + 1) * b - (r - 1) * a) ∧
    2 * r * a * b - (r - 1) * (a * a) ≤ (r + 1) * (b * b) := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ (r + 1) * b - (r - 1) * a := by
    have : 0 ≤ (r - 1) * (b - a) := Int.mul_nonneg (by omega) h1
    have hident : (r + 1) * b - (r - 1) * a = (r - 1) * (b - a) + 2 * b := by grind
    omega
  have hprod : 0 ≤ (b - a) * ((r + 1) * b - (r - 1) * a) := Int.mul_nonneg h1 h2
  have hfac : (r + 1) * (b * b) - (2 * r * a * b - (r - 1) * (a * a))
      = (b - a) * ((r + 1) * b - (r - 1) * a) := by grind
  exact ⟨hfac, by omega⟩
