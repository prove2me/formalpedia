-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.edge_incidence_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:50:00.380032+00:00
-- url     : https://prove2.me/submissions/e97cd95f-65f8-418d-97ad-0bf4e1c956c3

theorem solution (D p q : Int)
    (hp1 : p <= D) (hq1 : q <= D) :
    D * (p + q) <= D * D + p * q := by
  have h1 : 0 <= (D - p) * (D - q) := Int.mul_nonneg (by omega) (by omega)
  have hexp : (D - p) * (D - q) = D * D - D * q - p * D + p * q := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hc1 : p * D = D * p := Int.mul_comm p D
  have hc2 : D * (p + q) = D * p + D * q := Int.mul_add D p q
  omega
