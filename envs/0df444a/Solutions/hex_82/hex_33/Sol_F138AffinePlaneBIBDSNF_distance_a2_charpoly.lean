-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_a2_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:30:46.670903+00:00
-- url     : https://prove2.me/submissions/c0f29582-02c5-485b-8b65-14d772ba77f5

theorem solution (q lam : Int) :
    (lam + 2) * (lam + 4) - 4 * q = lam * lam + 6 * lam - 4 * (q - 2) := by
  have h1 : (lam + 2) * (lam + 4) = lam * (lam + 4) + 2 * (lam + 4) := Int.add_mul lam 2 (lam + 4)
  have h2 : lam * (lam + 4) = lam * lam + 4 * lam := by rw [Int.mul_add, Int.mul_comm lam 4]
  have h3 : 2 * (lam + 4) = 2 * lam + 8 := by rw [Int.mul_add]; rfl
  have h4 : 4 * (q - 2) = 4 * q - 8 := by rw [Int.mul_sub]; rfl
  omega
