-- Prove2me | solution 1 for QuantumThermomajorization.eto_subset_polytope_core_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:27:10.359604+00:00
-- url     : https://prove2.me/submissions/79938618-1cea-4c83-9a11-85af9c692218

theorem solution (g1 gi gk : Int)
    (hgk : 0 < gk) (hik : gk ≤ gi) (hi1 : gi ≤ g1) :
    (g1 - gk) * (g1 - gi + gk) - g1 * (g1 - gi) = gk * (gi - gk) ∧
    0 ≤ gk * (gi - gk) ∧
    g1 * (g1 - gi) ≤ (g1 - gk) * (g1 - gi + gk) ∧
    0 ≤ g1 - gi := by
  have hnn : 0 ≤ gk * (gi - gk) := Int.mul_nonneg (by omega) (by omega)
  have hident : (g1 - gk) * (g1 - gi + gk) - g1 * (g1 - gi) = gk * (gi - gk) := by grind
  exact ⟨hident, hnn, by omega, by omega⟩
