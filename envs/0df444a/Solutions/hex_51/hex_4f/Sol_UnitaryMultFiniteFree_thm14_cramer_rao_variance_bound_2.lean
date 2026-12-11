-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm14_cramer_rao_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:17:10.780312+00:00
-- url     : https://prove2.me/submissions/4b97b149-b083-475a-8d7f-11fa8cb9cdba

theorem solution (n C2 S Phi : Int)
    (hn : 0 < n) (hPhi : 0 ≤ Phi)
    (hVar : S * S ≤ n * C2)
    (hCS : (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n - C2)) :
    n * (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n * n - S * S) := by
  have hMul1 : n * ((n - 1) * (n - 1) * (S * S)) ≤ n * (4 * Phi * (n - C2)) :=
    Int.mul_le_mul_of_nonneg_left hCS (by omega)
  have hLHS : n * ((n - 1) * (n - 1) * (S * S)) = n * (n - 1) * (n - 1) * (S * S) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  have hMid : n * (4 * Phi * (n - C2)) = 4 * Phi * (n * n - n * C2) := by
    have p1 : n * (4 * Phi * (n - C2)) = 4 * Phi * (n * (n - C2)) := by
      rw [← Int.mul_assoc, Int.mul_comm n (4 * Phi), Int.mul_assoc]
    rw [p1, Int.mul_sub]
  have hRHS_le : 4 * Phi * (n * n - n * C2) ≤ 4 * Phi * (n * n - S * S) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [hLHS, hMid] at hMul1
  exact Int.le_trans hMul1 hRHS_le
