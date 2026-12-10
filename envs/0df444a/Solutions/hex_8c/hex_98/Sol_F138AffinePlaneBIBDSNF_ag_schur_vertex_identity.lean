-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.ag_schur_vertex_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:28:41.219057+00:00
-- url     : https://prove2.me/submissions/835eee38-f7cd-4fad-a5ba-5ad849cea822

theorem solution (q : Int) :
    (q + 1) * q - (q + 1) + 1 = q * q := by
  have h1 : (q + 1) * q = q * q + q := by rw [Int.add_mul, Int.one_mul]
  omega
