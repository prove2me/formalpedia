-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm14_cramer_rao_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:46.337847+00:00
-- url     : https://prove2.me/submissions/a1c10529-5da3-45e4-a0b1-64bdba0d84ad


theorem solution (n C2 S Phi : Int)
    (hn : 0 < n) (hPhi : 0 ≤ Phi)
    (hVar : S * S ≤ n * C2)
    (hCS : (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n - C2)) :
    n * (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n * n - S * S) := by
  have h1 := Int.mul_le_mul_of_nonneg_left hCS (show (0:Int) ≤ n by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hVar (show (0:Int) ≤ 4 * Phi by omega)
  have e1 : n * ((n - 1) * (n - 1) * (S * S)) = n * (n - 1) * (n - 1) * (S * S) := by grind
  have e2 : n * (4 * Phi * (n - C2)) = 4 * Phi * (n * n) - 4 * Phi * (n * C2) := by grind
  have e3 : 4 * Phi * (n * n - S * S) = 4 * Phi * (n * n) - 4 * Phi * (S * S) := by grind
  rw [e3, ← e1]; omega
